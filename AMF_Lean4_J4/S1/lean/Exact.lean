import Witness

/- Directly check both gates in the live environment.
   Rerun the script in a local proof, then pass two references as unused
   arguments. The new declaration is deliberately outside the original pool. -/
namespace ExactTest
open Lean
theorem augmented : ∀ (P Q R : Prop), (P ∧ Q → R) ↔ (P → Q → R) := by
  let h : ∀ (P Q R : Prop), (P ∧ Q → R) ↔ (P → Q → R) := by
    intros
    try simp_all
  exact (fun (_ : ∀ {α : Sort 1}, Nonempty α → α)
    (_ : ∀ {α : Sort 1} {r : α → α → Prop} {a b : α},
      r a b → Quot.mk r a = Quot.mk r b) => h)
    @Classical.choice @Quot.sound

def check (p : Name) (expected : List Name) (flags : List Bool) : CoreM Unit := do
  let axs ← collectAxioms p
  unless axs.size == expected.length && expected.all (fun a => axs.contains a) do
    throwError "wrong axiom set for {p}"
  let three := axs.size == 3
  let bs := [[], [``And.left], [``And.right], [``And.left,``And.right]]
  let actual ← bs.mapM (AMF.F1c.flag p)
  unless actual == flags do throwError "wrong flag for {p}"
  logInfo m!"{p} ban-only {actual} exact-three {actual.map (· && three)}"

run_meta do
  let t := [``propext, ``Classical.choice, ``Quot.sound]
  check ``Witness.S [``propext] [true,true,true,true]
  check ``Witness.G t [true,false,true,false]
  check ``Witness.T t [true,true,false,false]
  check ``augmented t [true,true,true,true]
end ExactTest
