import Selection

/-!
# A narrower policy family: no ban, or one dependency name banned

The candidate lists and dependency map stay fixed. For this family, matching the
intersection of the dependency sets suffices once emptiness also matches. The
empty list has every dependency mandatory by vacuity, so emptiness matters.
-/

namespace Selection.Single

universe u v
variable {I : Type u} {A : Type v}

def Feasible (d : I → List A) (xs : List I) (ban : A → Prop) : Prop :=
  ∃ p ∈ xs, Admissible d ban p

def Mandatory (d : I → List A) (xs : List I) (a : A) : Prop :=
  ∀ p ∈ xs, a ∈ d p

def Protected (d : I → List A) (xs kept : List I) : Prop :=
  (Feasible d xs (fun _ => False) ↔ Feasible d kept (fun _ => False)) ∧
  (∀ a : A, Feasible d xs (fun x => x = a) ↔ Feasible d kept (fun x => x = a))

variable (d : I → List A) (xs kept : List I)

theorem no_ban : Feasible d xs (fun _ => False) ↔ xs ≠ [] := by
  constructor
  · rintro ⟨_, hp, _⟩
    exact List.ne_nil_of_mem hp
  · intro hn
    cases xs with
    | nil => exact (hn rfl).elim
    | cons p _ => exact ⟨p, .head _, fun _ _ h => h⟩

variable [DecidableEq A]

/-- A ban on a single name blocks every candidate exactly when all use it. -/
theorem mandatory_iff_blocked (a : A) :
    Mandatory d xs a ↔ ¬ Feasible d xs (fun x => x = a) := by
  constructor
  · rintro mandatory ⟨p, hp, ok⟩
    exact ok a (mandatory p hp) rfl
  · intro blocked p hp
    match subsetDec [a] (d p) with
    | isTrue sub => exact sub (.head _)
    | isFalse no =>
      apply False.elim
      apply blocked
      refine ⟨p, hp, ?_⟩
      intro b hb eq
      subst b
      apply no
      intro x hx
      cases hx with
      | head => exact hb
      | tail _ h => exact (List.not_mem_nil h).elim

private theorem of_neg_iff {P Q : Prop} [Decidable P] [Decidable Q]
    (e : ¬ P ↔ ¬ Q) : P ↔ Q :=
  ⟨fun p => Decidable.of_not_not (fun nq => e.mpr nq p),
   fun q => Decidable.of_not_not (fun np => e.mp np q)⟩

/-- The criterion applies even when comparing two different subpopulations. -/
theorem protected_iff :
    Protected d xs kept ↔
    ((xs ≠ [] ↔ kept ≠ []) ∧ ∀ a, Mandatory d xs a ↔ Mandatory d kept a) := by
  constructor
  · rintro ⟨empty, single⟩
    refine ⟨(no_ban d xs).symm.trans (empty.trans (no_ban d kept)), ?_⟩
    intro a
    exact (mandatory_iff_blocked d xs a).trans
      ((not_congr (single a)).trans (mandatory_iff_blocked d kept a).symm)
  · rintro ⟨empty, same⟩
    refine ⟨(no_ban d xs).trans (empty.trans (no_ban d kept).symm), ?_⟩
    intro a
    unfold Feasible Admissible
    apply of_neg_iff
    exact (mandatory_iff_blocked d xs a).symm.trans
      ((same a).trans (mandatory_iff_blocked d kept a))

/-- With one possible dependency, the empty pool and a candidate using that
    dependency agree on all mandatory names. Only the no-ban case separates them. -/
theorem empty_edge :
    let deps : Unit → List Unit := fun _ => [()]
    (∀ a, Mandatory deps [()] a ↔ Mandatory deps [] a) ∧
    ¬ Protected deps [()] [] := by
  intro deps
  constructor
  · intro a
    cases a
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ _ _ => .head _⟩
  · intro safe
    exact ((protected_iff deps [()] []).mp safe).1.mp (by decide) rfl

/- Example with a,b,c,d encoded by 0,1,2,3. The dependency lists serve as IDs. -/
def four : List (List Nat) := [[0, 1], [1, 2], [0, 2], [3]]
def pair : List (List Nat) := [[0, 1], [3]]

attribute [local instance high] Selection.subsetDec

private theorem sub_pair : pair ⊆ four := by decide

private theorem no_common (a : Nat) : ¬ Mandatory id pair a := by
  intro h
  have disjoint : ∀ x ∈ [0, 1], ∀ y ∈ [3], x ≠ y := by decide
  exact disjoint a (h [0, 1] (.head _)) a (h [3] (.tail _ (.head _))) rfl

private theorem no_common_four (a : Nat) : ¬ Mandatory id four a :=
  fun h => no_common a (fun p hp => h p (sub_pair hp))

/-- Two distinct IDs suffice for no ban and all singleton bans. -/
theorem two_suffice : pair ⊆ four ∧ pair.length = 2 ∧ pair.Nodup ∧ Protected id four pair := by
  refine ⟨sub_pair, rfl, by decide, (protected_iff id four pair).mpr ⟨by decide, ?_⟩⟩
  intro a
  exact ⟨fun h => (no_common_four a h).elim, fun h => (no_common a h).elim⟩

/-- Any protected subpopulation must contain at least two entries. -/
theorem two_necessary {ys : List (List Nat)} (sub : ys ⊆ four)
    (safe : Protected id four ys) : 2 ≤ ys.length := by
  obtain ⟨nonempty, same⟩ := (protected_iff id four ys).mp safe
  cases ys with
  | nil => exact (nonempty.mp (by decide) rfl).elim
  | cons p tail =>
    cases tail with
    | nil =>
      have all_use : ∀ x ∈ four, ∃ a ∈ x, True := by decide
      obtain ⟨a, ha, _⟩ := all_use p (sub (.head _))
      apply False.elim
      apply no_common_four a
      apply (same a).mpr
      intro q hq
      cases hq with
      | head => exact ha
      | tail _ h => exact (List.not_mem_nil h).elim
    | cons q rest => exact Nat.le_add_left 2 rest.length

/-- Arbitrary bans force retention of every one of the four distinct IDs. -/
theorem all_four_necessary {ys : List (List Nat)} (sub : ys ⊆ four)
    (safe : ∀ ban : Nat → Prop, Feasible id four ban ↔ Feasible id ys ban) :
    four.Nodup ∧ four.length = 4 ∧ four ⊆ ys := by
  have unique : ∀ p ∈ four, ∀ q ∈ four, q ⊆ p → q = p := by decide
  have rep := (preserves_iff_represents id sub).mp safe
  refine ⟨by decide, rfl, ?_⟩
  intro p hp
  have minimal : Minimal id four p := by
    refine ⟨hp, ?_⟩
    intro q hq hqp
    cases unique p hp q hq hqp
    exact List.Subset.refl _
  obtain ⟨q, hq, hqp, _⟩ := rep p minimal
  exact (unique p hp q (sub hq) hqp) ▸ hq

/-- A concrete two-name ban separates the two populations. -/
theorem separating_ban :
    let ban := fun x : Nat => x = 0 ∨ x = 3
    Feasible id four ban ∧ ¬ Feasible id pair ban := by
  unfold Feasible Admissible
  decide

end Selection.Single

#print axioms Selection.Single.no_ban
#print axioms Selection.Single.mandatory_iff_blocked
#print axioms Selection.Single.protected_iff
#print axioms Selection.Single.empty_edge
#print axioms Selection.Single.two_suffice
#print axioms Selection.Single.two_necessary
#print axioms Selection.Single.all_four_necessary
#print axioms Selection.Single.separating_ban
