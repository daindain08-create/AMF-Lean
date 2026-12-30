import Std

/-!
# Which proofs may be discarded before the next ban?

Fix one goal, a finite list of already checked candidate IDs and an unchanged
dependency map. Membership is set-like: order and repeated IDs or dependencies
do not matter. Only the existence of an admissible witness is at issue.
Neither candidate discovery nor verification of the dependency map is modeled.
-/

namespace Selection

universe u v
variable {I : Type u} {A : Type v}

/-- No candidate in the population has a strict subset of this one's dependencies. -/
def Minimal (d : I → List A) (xs : List I) (p : I) : Prop :=
  p ∈ xs ∧ ∀ q ∈ xs, d q ⊆ d p → d p ⊆ d q

/-- Each minimal set has at least one representative. Extra copies are harmless. -/
def Represents (d : I → List A) (xs kept : List I) : Prop :=
  ∀ p, Minimal d xs p → ∃ q ∈ kept, d q ⊆ d p ∧ d p ⊆ d q

def Admissible (d : I → List A) (ban : A → Prop) (p : I) : Prop :=
  ∀ a ∈ d p, ¬ ban a

def Downward (d : I → List A) (ok : I → Prop) : Prop :=
  ∀ p q, d p ⊆ d q → ok q → ok p

theorem bans_downward (d : I → List A) (ban : A → Prop) :
    Downward d (Admissible d ban) :=
  fun _ _ sub ok a ha => ok a (sub ha)

variable [DecidableEq A]

-- Direct membership and inclusion decisions keep even propext out of the proofs.
private def member (a : A) : (xs : List A) → Decidable (a ∈ xs)
  | [] => isFalse List.not_mem_nil
  | x :: xs =>
    if h : a = x then isTrue (h.symm ▸ List.mem_cons_self)
    else match member a xs with
    | isTrue t => isTrue (.tail x t)
    | isFalse f => isFalse (by
        intro ha
        cases ha with
        | head => exact h rfl
        | tail _ t => exact f t)

local instance (priority := high) subsetDec (xs ys : List A) : Decidable (xs ⊆ ys) :=
  @List.decidableBAll A (fun a => a ∈ ys) (fun a => member a ys) xs

variable (d : I → List A) {xs kept : List I} {p : I}

/-- Every observed candidate lies above some inclusion-minimal candidate in the population. -/
theorem minimal_below (hp : p ∈ xs) :
    ∃ m, Minimal d xs m ∧ d m ⊆ d p := by
  induction xs generalizing p with
  | nil => exact (List.not_mem_nil hp).elim
  | cons x xs ih =>
    by_cases h : ∃ q ∈ xs, d q ⊆ d p
    · obtain ⟨q, hq, hqp⟩ := h
      obtain ⟨m, ⟨hm, minm⟩, hmq⟩ := ih hq
      have hmp := hmq.trans hqp
      by_cases hxm : d x ⊆ d m
      · refine ⟨x, ⟨.head _, ?_⟩, hxm.trans hmp⟩
        intro y hy hyx
        cases hy with
        | head => exact List.Subset.refl _
        | tail _ t => exact hxm.trans (minm y t (hyx.trans hxm))
      · refine ⟨m, ⟨.tail _ hm, ?_⟩, hmp⟩
        intro y hy hym
        cases hy with
        | head => exact (hxm hym).elim
        | tail _ t => exact minm y t hym
    · cases hp with
      | head =>
        refine ⟨x, ⟨.head _, ?_⟩, List.Subset.refl _⟩
        intro y hy hyp
        cases hy with
        | head => exact List.Subset.refl _
        | tail _ t => exact (h ⟨y, t, hyp⟩).elim
      | tail _ t => exact (h ⟨p, t, List.Subset.refl _⟩).elim

/-- A retained minimal witness uses only dependencies of the given candidate. -/
theorem retained_minimal_below (sub : kept ⊆ xs) (rep : Represents d xs kept)
    (hp : p ∈ xs) : ∃ q ∈ kept, Minimal d xs q ∧ d q ⊆ d p := by
  obtain ⟨m, hm, hmp⟩ := minimal_below d hp
  obtain ⟨q, hq, hqm, hmq⟩ := rep m hm
  refine ⟨q, hq, ⟨sub hq, ?_⟩, hqm.trans hmp⟩
  intro r hr hrq
  exact hqm.trans (hm.2 r hr (hrq.trans hqm))

theorem preserves_downward (sub : kept ⊆ xs) (rep : Represents d xs kept)
    {ok : I → Prop} (closed : Downward d ok) :
    (∃ p ∈ xs, ok p) ↔ ∃ q ∈ kept, ok q := by
  constructor
  · rintro ⟨p, hp, good⟩
    obtain ⟨q, hq, _, hqp⟩ := retained_minimal_below d sub rep hp
    exact ⟨q, hq, closed q p hqp good⟩
  · rintro ⟨q, hq, good⟩
    exact ⟨q, sub hq, good⟩

/-- Banning everything outside p's dependencies tests inclusion in that set. -/
theorem complement_ban (p q : I) :
    Admissible d (fun a => a ∉ d p) q ↔ d q ⊆ d p := by
  constructor
  · intro good a ha
    exact match member a (d p) with
    | isTrue h => h
    | isFalse h => (good a ha h).elim
  · exact fun sub _ ha missing => missing (sub ha)

/-- Necessity uses unrestricted bans. Sufficiency works for any family of bans. -/
theorem preserves_iff_represents (sub : kept ⊆ xs) :
    (∀ ban : A → Prop, (∃ p ∈ xs, Admissible d ban p) ↔
                        ∃ q ∈ kept, Admissible d ban q) ↔
    Represents d xs kept := by
  constructor
  · intro safe p hp
    obtain ⟨q, hq, good⟩ := (safe (fun a => a ∉ d p)).mp
      ⟨p, hp.1, (complement_ban d p p).mpr (List.Subset.refl _)⟩
    have hqp := (complement_ban d p q).mp good
    exact ⟨q, hq, hqp, hp.2 q (sub hq) hqp⟩
  · exact fun rep ban => preserves_downward d sub rep (bans_downward d ban)

/- An executable selector. Scan from right to left. Keep only inclusion-minimal sets,
   keeping the rightmost ID when several have the same dependency set. -/
private def insertMin (pool : List I) (x : I) (acc : List I) : List I :=
  if (∀ y ∈ pool, d y ⊆ d x → d x ⊆ d y) ∧ ¬ (∃ y ∈ acc, d y ⊆ d x)
  then x :: acc else acc

def frontier (xs : List I) : List I :=
  xs.foldr (insertMin d xs) []

private theorem scan_spec (pool ys : List I) (s : ys ⊆ pool) :
    let acc := ys.foldr (insertMin d pool) []
    acc ⊆ ys ∧ (∀ q ∈ acc, Minimal d pool q) ∧
    acc.Pairwise (fun p q => ¬ d p ⊆ d q ∧ ¬ d q ⊆ d p) ∧
    (∀ p ∈ ys, Minimal d pool p → ∃ q ∈ acc, d q ⊆ d p) := by
  induction ys with
  | nil =>
    exact ⟨List.Subset.refl _, fun _ h => (List.not_mem_nil h).elim,
           .nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x ys ih =>
    obtain ⟨sub, mins, pairs, cov⟩ := ih (fun _ h => s (.tail x h))
    let acc := ys.foldr (insertMin d pool) []
    have lift : acc ⊆ x :: ys := fun _ h => .tail _ (sub h)
    have hx : x ∈ pool := s (.head _)
    rw [List.foldr_cons]
    unfold insertMin
    split
    next h =>
      refine ⟨?_, ?_, .cons ?_ pairs, ?_⟩
      · intro y hy
        cases hy with
        | head => exact .head _
        | tail _ t => exact lift t
      · intro y hy
        cases hy with
        | head => exact ⟨hx, h.1⟩
        | tail _ t => exact mins y t
      · intro y hy
        have no : ¬ d y ⊆ d x := fun hyx => h.2 ⟨y, hy, hyx⟩
        exact ⟨fun hxy => no ((mins y hy).2 x hx hxy), no⟩
      · intro p hp mp
        cases hp with
        | head => exact ⟨x, .head _, List.Subset.refl _⟩
        | tail _ t =>
          obtain ⟨q, hq, hqp⟩ := cov p t mp
          exact ⟨q, .tail _ hq, hqp⟩
    next h =>
      refine ⟨lift, mins, pairs, ?_⟩
      intro p hp mp
      cases hp with
      | head =>
        by_cases seen : ∃ q ∈ acc, d q ⊆ d x
        · exact seen
        · exact (h ⟨mp.2, seen⟩).elim
      | tail _ t => exact cov p t mp

/-- Exactly one representative for each minimal dependency set. -/
theorem frontier_spec (xs : List I) :
    frontier d xs ⊆ xs ∧ (∀ q ∈ frontier d xs, Minimal d xs q) ∧
    (frontier d xs).Pairwise (fun p q => ¬ d p ⊆ d q ∧ ¬ d q ⊆ d p) ∧
    Represents d xs (frontier d xs) := by
  obtain ⟨sub, mins, pairs, cov⟩ := scan_spec d xs xs (List.Subset.refl _)
  refine ⟨sub, mins, pairs, ?_⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := cov p hp.1 hp
  exact ⟨q, hq, hqp, hp.2 q (sub hq) hqp⟩

theorem frontier_preserves (xs : List I) (ban : A → Prop) :
    (∃ p ∈ xs, Admissible d ban p) ↔ ∃ q ∈ frontier d xs, Admissible d ban q := by
  obtain ⟨sub, _, _, rep⟩ := frontier_spec d xs
  exact (preserves_iff_represents d sub).mpr rep ban

/-- Given an admissible candidate, the selector returns a minimal one below it. -/
theorem frontier_witness {ban : A → Prop} (hp : p ∈ xs) (good : Admissible d ban p) :
    ∃ q ∈ frontier d xs, Minimal d xs q ∧ d q ⊆ d p ∧ Admissible d ban q := by
  obtain ⟨sub, _, _, rep⟩ := frontier_spec d xs
  obtain ⟨q, hq, mq, hqp⟩ := retained_minimal_below d sub rep hp
  exact ⟨q, hq, mq, hqp, bans_downward d ban q p hqp good⟩

-- Order and multiplicity do not change the set. The rightmost copy wins.
example : frontier id [[0], [1, 2], [2, 1], [0, 1], [0, 0]] = [[2, 1], [0, 0]] := by decide
example : frontier id ([[], [], [0], [1]] : List (List Nat)) = [[]] := by decide
example : frontier id ([] : List (List Nat)) = [] := by decide

/-- The uniquely shortest candidate [0] fails the ban on 0. The incomparable
    [1, 2] survives. Here the IDs are the dependency lists themselves. -/
theorem cardinality_counterexample :
    let p : List Nat := [0]
    let q : List Nat := [1, 2]
    let ban := fun a : Nat => a = 0
    p.Nodup ∧ q.Nodup ∧ p.length < q.length ∧ ¬ p ⊆ q ∧ ¬ q ⊆ p ∧
    (∃ r ∈ [p, q], Admissible id ban r) ∧ ¬ (∃ r ∈ [p], Admissible id ban r) := by
  unfold Admissible
  decide

end Selection

#print axioms Selection.bans_downward
#print axioms Selection.complement_ban
#print axioms Selection.minimal_below
#print axioms Selection.retained_minimal_below
#print axioms Selection.preserves_downward
#print axioms Selection.preserves_iff_represents
#print axioms Selection.cardinality_counterexample
#print axioms Selection.frontier_spec
#print axioms Selection.frontier_preserves
#print axioms Selection.frontier_witness
