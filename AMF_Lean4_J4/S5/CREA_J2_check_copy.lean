import Lean
open Lean
theorem S : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R) := by intro P Q R; try simp_all
theorem G : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R) := by intro P Q R; grind
theorem T : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R) := by intro P Q R; constructor <;> grind
-- S に3公理への無意味な参照だけを足した証明
theorem padS : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R) :=
  (fun (_ : ∀ {a b : Prop}, (a ↔ b) → a = b) (_ : ∀ {α : Sort 1}, Nonempty α → α)
    (_ : ∀ {α : Sort 1} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b) => S)
  @propext @Classical.choice @Quot.sound

partial def clo (env : Environment) (todo : List Name) (s : NameSet) : NameSet :=
  match todo with
  | [] => s
  | n :: r => if s.contains n then clo env r s else
    let s := s.insert n
    match env.find? n with
    | none => clo env r s
    | some c =>
      let u := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let extra := match c with
        | .inductInfo i => i.ctors ++ i.all
        | .ctorInfo i => [i.induct]
        | .recInfo i => i.all
        | _ => []
      clo env (u.toList ++ extra ++ r) s
def ns : List Name := [`Nat,`List,`And,`Or,`Eq,`Iff,`Prod,`Bool,`Classical,`Quot]
def ax : List Name := [`propext,`Classical.choice,`Quot.sound]
def mon (env : Environment) (n : Name) : List Name :=
  let c := (env.find? n).get!
  let b := clo env ((c.value? (allowOpaque := true)).get!.getUsedConstants.toList) {}
  let t := clo env c.type.getUsedConstants.toList {}
  (b.toList.filter fun m => ax.contains m ||
    (!t.contains m && ns.contains m.getPrefix && (match env.find? m with | some (.thmInfo _) => true | _ => false))).mergeSort (·.toString ≤ ·.toString)
theorem G25 : ∀ P Q : Prop, P → Q → P ∧ Q := by intro P Q hp hq; grind
theorem T25 : ∀ P Q : Prop, P → Q → P ∧ Q := by intro P Q hp hq; constructor <;> grind
-- S⁺: 登録IDを参照しない補完
theorem Sp : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R) :=
  (fun (_ : ∀ {α : Sort 1}, Nonempty α → α)
    (_ : ∀ {α : Sort 1} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b) =>
    (by intro P Q R; try simp_all : ∀ P Q R : Prop, ((P ∧ Q) → R) ↔ (P → Q → R))) @Classical.choice @Quot.sound
theorem e1 : ∀ a b c : Nat, a + b = c + b → a = c := by intro a b c h; omega
theorem e2 : ∀ a b : Nat, a * b = b * a := by intro a b; grind
theorem e3 : ∀ a b c : Nat, a ≤ b → b < c → a < c + 1 := by grind
theorem e4 : ∀ (l : List Nat), (l ++ []).length = l.length := by simp
theorem e5 : ∀ (x : Nat), x ∈ [1,2,3] → x < 4 := by simp
theorem e6 : ∀ (f g : Nat → Nat), f = g → f 7 = g 7 := by intro f g h; simp [h]
theorem e7 : ∀ a b : Bool, (a && b) = (b && a) := by decide
theorem e8 : ∀ P Q : Prop, ¬(P ∧ Q) ↔ (P → ¬Q) := by grind

-- 文言付き panic は既定値と定義的に等しい
example {α : Sort u} [Inhabited α] (a b : String) (c d : Nat) (e : String) :
    panicWithPosWithDecl a b c d e = (default : α) := rfl

open Lean Elab Command in
/-- root の証明が到達する監視対象の定理(と、それに到達する全宣言)を新しい名前で複製する -/
partial def launder (root new : Name) : CommandElabM Nat := do
  let env0 ← getEnv
  let bad : NameSet := (mon env0 root).foldl (fun s n => if ax.contains n then s else s.insert n) {}
  let memo ← IO.mkRef ({} : NameMap Bool)
  let deps (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++
    ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let rec needs (n : Name) : CommandElabM Bool := do
    if bad.contains n then return true
    if let some b := (← memo.get).find? n then return b
    memo.modify (·.insert n false)
    let some c := env0.find? n | return false
    let mut r := false
    for m in deps c do if ← needs m then r := true
    memo.modify (·.insert n r); return r
  -- autoParam T tac は T と定義的に等しい。tac(構文木)経由の String 参照を除く
  let strip (e : Expr) : Expr := e.replace fun
    | .app (.app (.const ``autoParam _) t) _ => some t
    | .app (.app (.app (.app (.app (.app (.app (.const ``panicWithPosWithDecl us) t) i) _) _) _) _) _ =>
      some (.app (.app (.const ``Inhabited.default us) t) i)
    | _ => none
  let strip (e : Expr) : Expr := strip (strip (strip e))
  let sdeps (c : ConstantInfo) : Array Name := (strip c.type).getUsedConstants ++
    ((c.value? (allowOpaque := true)).map (fun v => (strip v).getUsedConstants)).getD #[]
  let mp ← IO.mkRef ({} : NameMap Name)
  let cnt ← IO.mkRef 0
  let rec go (n tgt : Name) : CommandElabM Unit := do
    if (← mp.get).contains n then return
    let c := (env0.find? n).get!
    for m in sdeps c do
      if m != n then if ← needs m then go m (`Fresh ++ new ++ m)
    let mm ← mp.get
    let sub (e : Expr) := (strip e).replace fun
      | .const k us => (mm.find? k).map (.const · us)
      | _ => none
    let d ← match c with
      | .thmInfo i => pure <| Declaration.thmDecl { i with name := tgt, type := sub i.type, value := sub i.value, all := [tgt] }
      | .defnInfo i => pure <| Declaration.defnDecl { i with name := tgt, type := sub i.type, value := sub i.value, all := [tgt] }
      | _ => throwError "cannot copy {n}"
    liftCoreM <| addDecl d
    mp.modify (·.insert n tgt); cnt.modify (· + 1)
  go root new
  cnt.get
open Lean Elab Command in
run_cmd do
  logInfo m!"S+ {mon (← getEnv) `Sp}"
  for r in [`S,`G,`T,`Sp,`e1,`e2,`e3,`e4,`e5,`e6,`e7,`e8] do
    let new := `L ++ r
    try
      let k ← launder r new
      let env ← getEnv
      let some a := env.find? r | throwError "?"
      let some b := env.find? new | throwError "?"
      let s ← collectAxioms new
      logInfo m!"{r}: monitored {(mon env r).length} -> {(mon env new).length} (axioms only: {(mon env new).all ax.contains}); copies {k}; same type {a.type == b.type}; axioms {s}"
    catch e => logInfo m!"{r}: FAILED {e.toMessageData}"
