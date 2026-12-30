import Selection

/- J0. A policy specifies an exact profile and an arbitrary ban on monitored
   dependencies. The profile can, for example, be a canonical axiom list.
   All candidates in the input list are assumed checked for the same goal.
   Nothing here infers the tags or the dependency sets from Lean declarations. -/
namespace Profile
open Selection
universe u v w
variable {I : Type u} {A : Type v} {T : Type w} [DecidableEq A] [DecidableEq T]
variable (d : I → List A) (tag : I → T) {xs kept : List I}

def slice (tag : I → T) (key : T) : List I → List I
  | [] => []
  | x :: rest => if tag x = key then x :: slice tag key rest else slice tag key rest

theorem slice_mem {p : I} {key : T} :
    p ∈ slice tag key xs ↔ p ∈ xs ∧ tag p = key := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | cons x tail ih =>
    change p ∈ (if tag x = key then x :: slice tag key tail else slice tag key tail) ↔ _
    by_cases hx : tag x = key
    · rw [if_pos hx]
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _,hx⟩
        | tail _ hp => exact ⟨.tail _ (ih.mp hp).1,(ih.mp hp).2⟩
      · rintro ⟨h,ht⟩
        cases h with
        | head => exact .head _
        | tail _ hp => exact .tail _ (ih.mpr ⟨hp,ht⟩)
    · rw [if_neg hx]
      constructor
      · intro hp
        exact ⟨.tail _ (ih.mp hp).1,(ih.mp hp).2⟩
      · rintro ⟨h,ht⟩
        cases h with
        | head => exact (hx ht).elim
        | tail _ hp => exact ih.mpr ⟨hp,ht⟩

def Usable (d : I → List A) (tag : I → T) (pool : List I) (key : T) (ban : A → Prop) :=
  ∃ p ∈ pool, tag p = key ∧ Admissible d ban p

omit [DecidableEq A] in
theorem in_slice (key : T) (ban : A → Prop) :
    Usable d tag xs key ban ↔ ∃ p ∈ slice tag key xs, Admissible d ban p := by
  constructor
  · rintro ⟨p,hp,ht,ok⟩
    exact ⟨p,(slice_mem tag).mpr ⟨hp,ht⟩,ok⟩
  · rintro ⟨p,hp,ok⟩
    obtain ⟨hx,ht⟩ := (slice_mem tag).mp hp
    exact ⟨p,hx,ht,ok⟩

theorem preserves_profiles_iff (sub : kept ⊆ xs) :
    (∀ key ban, Usable d tag xs key ban ↔ Usable d tag kept key ban) ↔
    ∀ key, Represents d (slice tag key xs) (slice tag key kept) := by
  have hsub (key : T) : slice tag key kept ⊆ slice tag key xs := by
    intro p hp
    obtain ⟨hk,ht⟩ := (slice_mem tag).mp hp
    exact (slice_mem tag).mpr ⟨sub hk,ht⟩
  constructor
  · intro safe key
    apply (preserves_iff_represents d (hsub key)).mp
    intro ban
    exact (in_slice d tag key ban).symm.trans ((safe key ban).trans (in_slice d tag key ban))
  · intro rep key ban
    have h := (preserves_iff_represents d (hsub key)).mpr (rep key) ban
    exact (in_slice d tag key ban).trans (h.trans (in_slice d tag key ban).symm)

theorem filter_first (xs : List I) (key : T) (ban : A → Prop) :
    Usable d tag xs key ban ↔
      ∃ p ∈ frontier d (slice tag key xs), Admissible d ban p :=
  (in_slice d tag key ban).trans (frontier_preserves d _ ban)

/-- Two candidates, one optional dependency. A ban-only reduction loses
    the sole answer when the client requires exactly the nonempty profile. -/
theorem dropped_profile :
    let xs : List (List Nat) := [[], [0]]
    frontier id xs = [[]] ∧
    Usable id id xs [0] (fun _ => False) ∧
    ¬ Usable id id (frontier id xs) [0] (fun _ => False) := by
  unfold Usable Admissible
  decide
end Profile

#print axioms Profile.preserves_profiles_iff
#print axioms Profile.filter_first
#print axioms Profile.dropped_profile
