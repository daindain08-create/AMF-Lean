import Std

/-!
Two candidate proofs have the same goal and the same exact axiom profile.
L and R list their monitored dependencies. A ban is any predicate on names.
A request succeeds when at least one retained candidate avoids the ban.
-/
namespace PairRetention

universe u
variable {α : Type u} {L R : List α}

def Allowed (xs : List α) (ban : α → Prop) : Prop :=
  ∀ x ∈ xs, ¬ ban x

/-- Keep the first candidate alone and preserve every availability answer. -/
def Keeps (L R : List α) : Prop :=
  ∀ ban : α → Prop, (Allowed L ban ∨ Allowed R ban) ↔ Allowed L ban

/-- A name in L but absent from R can be banned on its own. -/
def Difference (L R : List α) : Prop :=
  ∃ x ∈ L, x ∉ R

-- Direct membership proofs keep the results free of propositional extensionality.
private theorem filter_mem {scope : α → Bool} {x : α} :
    x ∈ L.filter scope ↔ x ∈ L ∧ scope x = true := by
  induction L with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | cons y ys ih =>
    by_cases h : scope y = true
    · rw [List.filter_cons_of_pos h]
      constructor
      · intro hx
        cases hx with
        | head => exact ⟨.head _, h⟩
        | tail _ ht => exact ⟨.tail _ (ih.mp ht).1, (ih.mp ht).2⟩
      · rintro ⟨hx, hs⟩
        cases hx with
        | head => exact .head _
        | tail _ ht => exact .tail _ (ih.mpr ⟨ht, hs⟩)
    · rw [List.filter_cons_of_neg h]
      constructor
      · intro hx
        exact ⟨.tail _ (ih.mp hx).1, (ih.mp hx).2⟩
      · rintro ⟨hx, hs⟩
        cases hx with
        | head => exact (h hs).elim
        | tail _ ht => exact ih.mpr ⟨ht, hs⟩

theorem restrict_subset (scope : α → Bool) (h : L ⊆ R) :
    L.filter scope ⊆ R.filter scope := by
  intro x hx
  obtain ⟨hl, hs⟩ := filter_mem.mp hx
  exact filter_mem.mpr ⟨h hl, hs⟩

variable [DecidableEq α]

private def member (x : α) : (xs : List α) → Decidable (x ∈ xs)
  | [] => .isFalse List.not_mem_nil
  | y :: ys =>
    if h : x = y then .isTrue (h.symm ▸ List.mem_cons_self)
    else match member x ys with
    | .isTrue t => .isTrue (.tail _ t)
    | .isFalse f => .isFalse (by
        intro hx
        cases hx with
        | head => exact h rfl
        | tail _ t => exact f t)

local instance (priority := high) memberDec (x : α) (xs : List α) :
    Decidable (x ∈ xs) := member x xs

theorem keeps_iff_subset : Keeps L R ↔ L ⊆ R := by
  constructor
  · intro keep x hx
    by_cases h : x ∈ R
    · exact h
    · have ok : Allowed R (fun y => y = x) := by
        intro y hy e
        exact h (e ▸ hy)
      exact ((keep _).mp (.inr ok) x hx rfl).elim
  · intro sub ban
    constructor
    · rintro (ok | ok)
      · exact ok
      · exact fun x hx => ok x (sub hx)
    · exact Or.inl

private theorem missing_or_subset : Difference L R ∨ L ⊆ R := by
  induction L with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons x xs ih =>
    by_cases h : x ∈ R
    · rcases ih with ⟨y, hy, absent⟩ | sub
      · exact .inl ⟨y, .tail _ hy, absent⟩
      · right
        intro y hy
        cases hy with
        | head => exact h
        | tail _ t => exact sub t
    · exact .inl ⟨x, .head _, h⟩

theorem fails_iff_difference : ¬ Keeps L R ↔ Difference L R := by
  constructor
  · intro fail
    exact (missing_or_subset (L := L) (R := R)).resolve_right
      (fun sub => fail (keeps_iff_subset.mpr sub))
  · rintro ⟨x, hx, absent⟩ keep
    exact absent (keeps_iff_subset.mp keep hx)

/-- Each singleton fails for some ban precisely when each side has a private name. -/
theorem neither_iff : (¬ Keeps L R ∧ ¬ Keeps R L) ↔
    (Difference L R ∧ Difference R L) :=
  and_congr fails_iff_difference fails_iff_difference

theorem keeps_after_restriction (scope : α → Bool) (h : Keeps L R) :
    Keeps (L.filter scope) (R.filter scope) :=
  keeps_iff_subset.mpr (restrict_subset scope (keeps_iff_subset.mp h))

end PairRetention

#print axioms PairRetention.keeps_iff_subset
#print axioms PairRetention.fails_iff_difference
#print axioms PairRetention.neither_iff
#print axioms PairRetention.restrict_subset
#print axioms PairRetention.keeps_after_restriction
