/- A request uses a goal-profile class code c and an arbitrary predicate
   on name indices. A row is a class code and a bit mask for its support.
   A seed has one ID and a finite menu of available output rows. -/
namespace Menu
abbrev Row := Nat × Nat
abbrev Seed := Nat × List Row

def passes (r : Row) (c : Nat) (b : Nat → Prop) : Prop :=
  r.1 = c ∧ ∀ i, r.2.testBit i = true → ¬ b i

def Covers (orig : List Row) (K : List Seed) : Prop :=
  ∀ c b, (∃ r ∈ orig, passes r c b) →
    ∃ s ∈ K, ∃ y ∈ s.2, passes y c b

def supplies (s : Seed) (r : Row) : Bool :=
  s.2.any fun y => (y.1 == r.1) && ((y.2 &&& r.2) == y.2)

def serves (K : List Seed) (r : Row) : Bool :=
  K.any fun s => supplies s r

private theorem bits {i j : Nat} :
    i &&& j = i ↔ (∀ k, i.testBit k = true → j.testBit k = true) := by
  constructor
  · intro h k hk
    have f := congrArg (fun x : Nat => x.testBit k) h
    change (i &&& j).testBit k = i.testBit k at f
    rw [Nat.testBit_and, hk, Bool.true_and] at f
    exact f
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases hk : i.testBit k with
    | false => rfl
    | true => rw [h k hk]; rfl

theorem cover_iff (orig : List Row) (K : List Seed) :
    Covers orig K ↔ orig.all (serves K) = true := by
  rw [List.all_eq_true]
  constructor
  · intro cov r hr
    obtain ⟨s,hs,y,hy,hc,hb⟩ := cov r.1 (fun i => r.2.testBit i = false)
      ⟨r,hr,rfl,fun _ h f => Bool.noConfusion (h.symm.trans f)⟩
    refine List.any_eq_true.mpr ⟨s,hs,List.any_eq_true.mpr ⟨y,hy,?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr hc,beq_iff_eq.mpr (bits.mpr ?_)⟩
    intro k hk
    cases h : r.2.testBit k with
    | true => rfl
    | false => exact (hb k hk h).elim
  · rintro h c b ⟨r,hr,hc,hb⟩
    obtain ⟨s,hs,u⟩ := List.any_eq_true.mp (h r hr)
    obtain ⟨y,hy,v⟩ := List.any_eq_true.mp u
    obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨s,hs,y,hy,(beq_iff_eq.mp a).trans hc,
      fun k h => hb k ((bits.mp (beq_iff_eq.mp t)) k h)⟩

private theorem count_union (p q : Row → Bool) (rs : List Row) :
    rs.countP (fun r => p r || q r) ≤ rs.countP p + rs.countP q := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons a rs ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp only [Bool.or_false,
      Bool.or_true, if_true, Bool.false_eq_true, if_false] <;> omega

private theorem cap {pool K : List Seed} (ob : List Row)
    (one : ∀ s ∈ pool, ob.countP (supplies s) ≤ 1)
    (sub : K ⊆ pool) : ob.countP (serves K) ≤ K.length := by
  induction K with
  | nil =>
    change ob.countP (fun _ => false) ≤ 0
    simp
  | cons a K ih =>
    have ha := one a (sub (List.Mem.head _))
    have hK := ih (fun _ hx => sub (List.Mem.tail _ hx))
    have h := count_union (supplies a) (serves K) ob
    change ob.countP (fun r => supplies a r || serves K r) ≤ K.length + 1
    rw [Nat.add_comm K.length]
    exact Nat.le_trans h (Nat.add_le_add ha hK)

theorem lower {old ob : List Row} {pool : List Seed}
    (part : ob ⊆ old) (one : pool.all (fun s => decide (ob.countP (supplies s) ≤ 1)) = true)
    (K : List Seed) (sub : K ⊆ pool) (h : Covers old K) : ob.length ≤ K.length := by
  have h' := List.all_eq_true.mp ((cover_iff _ _).mp h)
  have eq : ob.countP (serves K) = ob.length :=
    List.countP_eq_length.mpr (fun r hr => h' r (part hr))
  exact eq ▸ cap ob (fun s hs => of_decide_eq_true (List.all_eq_true.mp one s hs)) sub
end Menu
