import Basic

/- Reconstruct n20 with the three observed L6 scripts. The archived full
   recheck uses L6's separate per-candidate process and name filter.
   Here the unmodified RC1 checker receives just two monitored names. -/
namespace Witness
theorem S : ∀ (P Q R : Prop), (P ∧ Q → R) ↔ (P → Q → R) := by
  intros
  try simp_all
theorem G : ∀ (P Q R : Prop), (P ∧ Q → R) ↔ (P → Q → R) := by
  intros
  grind
theorem T : ∀ (P Q R : Prop), (P ∧ Q → R) ↔ (P → Q → R) := by
  intros
  constructor <;> grind
#print axioms S
#print axioms G
#print axioms T
#amf_status G, T avoiding [And.left]
#amf_status G, T avoiding [And.right]
#amf_review G, T avoiding [And.left, And.right] proposal "HOLD"
end Witness
