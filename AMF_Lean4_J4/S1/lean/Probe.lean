import Lean
open Lean Meta

namespace L4Extract
private def names (s : NameSet) : Array String :=
  (s.toList.map fun n => n.toString).toArray

-- T = type and structural references, V = references in the declared value.
-- A reference can be present in both sets. Unknown data must not mean zero.
private def rowOf (c : ConstantInfo) : Json := Id.run do
  let t := c.type.getUsedConstantsAsSet
  let (fixed,val) := match c.value? (allowOpaque := true) with
    | some v => (t,v.getUsedConstantsAsSet)
    | none => (c.getUsedConstantsAsSet,{})
  let k := match c with
    | .thmInfo _ => "thm"
    | .defnInfo _ => "def"
    | .opaqueInfo _ => "opaque"
    | _ => "fixed"
  return toJson (c.name.toString,k,names fixed,names val)

private def dumpOne (env : Environment) (n : Name) : MetaM Json := do
  let some c := env.find? n | throwError "ABSENT {n}"
  let axs ← collectAxioms n
  for a in axs do
    unless [``propext,``Classical.choice,``Quot.sound].contains a do
      throwError "UNAPPROVED {n} {a}"
  if let .thmInfo t := c then
    let .ok ty := Kernel.check env {} t.value | throwError "CANNOT_CHECK {n}"
    let .ok true := Kernel.isDefEq env {} ty t.type | throwError "MISMATCH {n}"
  return toJson (n.toString,reprStr c.type,(axs.map (·.toString)))

def exportGraph (targets edits bans : List Name) : MetaM Unit := do
  let env ← getEnv
  for k in bans do
    if (env.find? k).isNone then throwError "MISSING_POLICY_NAME {k}"
  for k in targets do
    let .thmInfo _ ← getConstInfo k | throwError "NOT_A_THEOREM"
  let checks ← (targets ++ edits).mapM (dumpOne env)
  let mut todo := targets ++ edits
  let mut seen : NameSet := {}
  let mut rows : Array Json := #[]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "NO_DECLARATION {n}"
    todo := c.getUsedConstantsAsSet.toList ++ todo
    rows := rows.push (rowOf c)
  let obj := Json.mkObj [("rows",toJson rows),("checks",toJson checks),
                       ("targets",toJson (targets.map (·.toString))),
                       ("policy",toJson (bans.map (·.toString)))]
  IO.FS.writeFile "graph.json" obj.compress
end L4Extract
