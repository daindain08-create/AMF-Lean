
private theorem sub {α : Type} [BEq α] [LawfulBEq α] (x y : List α)
    (h : x.all y.contains = true) : x ⊆ y :=
  fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp h _ hx)

theorem upper39 :
    chosen ⊆ pool ∧ chosen.length = 39 ∧ Covers old chosen := by
  refine ⟨sub chosen pool ?_, ?_, (Menu.cover_iff _ _).mpr ?_⟩
  all_goals decide +kernel

theorem lower39 (K : List Seed) (hk : K ⊆ pool) (h : Covers old K) :
    39 ≤ K.length := by
  have part : obligations ⊆ old := sub obligations old (by decide +kernel)
  have cap : pool.all (fun s => decide (obligations.countP (supplies s) ≤ 1)) = true := by
    decide +kernel
  exact Menu.lower part cap K hk h

theorem minimum39 :
    (∃ K : List Seed, K ⊆ pool ∧ K.length = 39 ∧ Covers old K) ∧
    (∀ K : List Seed, K ⊆ pool → Covers old K → 39 ≤ K.length) :=
  ⟨⟨chosen,upper39⟩,lower39⟩

#print axioms Menu.cover_iff
#print axioms minimum39
end FixedCopy
