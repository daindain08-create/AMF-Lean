open Lean Elab Command in
/-- CREA copier v2: v1 と同じ1回の複製。帰納型(単独・入れ子なし)も複製し、到達判定を抽出器と同じグラフで行う -/
partial def launder (root new : Name) : CommandElabM Nat := do
  let env0 ← getEnv
  let bad : NameSet := (mon env0 root).foldl (fun s n => if ax.contains n then s else s.insert n) {}
  -- 抽出器と同じ参照グラフを逆向きにたどり、監視名へ到達する宣言を求める
  let mut rev : NameMap (List Name) := {}
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env0.find? n | throwError "absent {n}"
    for m in c.getUsedConstantsAsSet.toList do
      rev := rev.insert m (n :: (rev.find? m).getD [])
      todo := m :: todo
  let mut need : NameSet := {}
  todo := bad.toList
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if need.contains n then continue
    need := need.insert n
    todo := (rev.find? n).getD [] ++ todo
  let needs := need
  let rec strip (e : Expr) : Expr :=
    let e' := e.replace fun
      | .app (.app (.const ``autoParam _) t) _ => some t
      | .app (.app (.app (.app (.app (.app (.app (.const ``panicWithPosWithDecl us) t) i) _) _) _) _) _ =>
        some (.app (.app (.const ``Inhabited.default us) t) i)
      | _ => none
    if e' == e then e else strip e'
  let mp ← IO.mkRef ({} : NameMap Name)
  let cnt ← IO.mkRef 0
  let rec ren (mm : NameMap Name) (e : Expr) : Expr := e.replace fun
    | .const k us => (mm.find? k).map (.const · us)
    | .proj s i b => (mm.find? s).map (.proj · i (ren mm b))
    | _ => none
  let rec go (n tgt : Name) : CommandElabM Unit := do
    if (← mp.get).contains n then return
    let c := (env0.find? n).get!
    let visit (e : Expr) (skip : List Name) : CommandElabM Unit := do
      for m in (strip e).getUsedConstants do
        if !skip.contains m && needs.contains m then go m (`Fresh ++ new ++ m)
    match c with
    | .ctorInfo i => go i.induct (`Fresh ++ new ++ i.induct)
    | .recInfo i => go i.all.head! (`Fresh ++ new ++ i.all.head!)
    | .inductInfo i =>
      unless i.all.length == 1 && i.numNested == 0 && !i.isUnsafe do throwError "cannot copy {n}"
      let cts := i.ctors.map fun k => (k, (env0.find? k).get!.type)
      let own := n :: i.ctors
      visit i.type own
      for (_, ty) in cts do visit ty own
      if (← mp.get).contains n then return
      mp.modify (·.insert n tgt)
      let mm ← mp.get
      let f (e : Expr) := ren mm (strip e)
      liftCoreM <| addDecl <| .inductDecl i.levelParams i.numParams
        [{ name := tgt, type := f i.type,
           ctors := cts.map fun (k, ty) => { name := `Fresh ++ new ++ k, type := f ty } }] false
      for k in i.ctors do mp.modify (·.insert k (`Fresh ++ new ++ k))
      mp.modify (·.insert (n ++ `rec) (tgt ++ `rec))
      cnt.modify (· + 1)
    | _ =>
      visit c.type [n]
      if let some v := c.value? (allowOpaque := true) then visit v [n]
      if (← mp.get).contains n then return
      let mm ← mp.get
      let f (e : Expr) := ren mm (strip e)
      let d ← match c with
        | .thmInfo i => pure <| Declaration.thmDecl { i with name := tgt, type := f i.type, value := f i.value, all := [tgt] }
        | .defnInfo i => pure <| Declaration.defnDecl { i with name := tgt, type := f i.type, value := f i.value, all := [tgt] }
        | _ => throwError "cannot copy {n}"
      liftCoreM <| addDecl d
      mp.modify (·.insert n tgt); cnt.modify (· + 1)
  go root new
  cnt.get

