import Selection

/- One goal. The inputs are checked labels, NOT Lean declarations.
   Tags are canonical lists of observed axiom names. A new term is modeled by
   a seed whose tag is included in t, with monitored set d(p) ∪ t.
   This file reasons about that model only. -/
namespace Coverage
open Selection
universe u v
variable {I : Type u} {A : Type v}
variable (d a : I → List A) (allowed : List A → Prop)
variable {P K : List I}

def Fixed (pool : List I) (t : List A) (b : A → Prop) : Prop :=
  ∃ p ∈ pool, a p = t ∧ Admissible d b p

def Gen (pool : List I) (t : List A) (b : A → Prop) : Prop :=
  ∃ p ∈ pool, a p ⊆ t ∧ Admissible d b p ∧ ∀ x ∈ t, ¬b x

def NoExtra (orig seeds : List I) : Prop :=
  ∀ t, allowed t → ∀ p ∈ seeds, a p ⊆ t →
    ∃ q ∈ orig, a q = t ∧ d q ⊆ d p ++ t

theorem fixed_to_gen (inc : ∀ p ∈ P, a p ⊆ d p)
    {t : List A} {b : A → Prop} (h : Fixed d a P t b) : Gen d a P t b := by
  obtain ⟨p,hp,rfl,ok⟩ := h
  exact ⟨p,hp,List.Subset.refl _,ok,fun x hx => ok x (inc p hp hx)⟩

variable [DecidableEq A]

theorem cover_iff (sub : K ⊆ P)
    (inc : ∀ p ∈ P, a p ⊆ d p)
    (mono : ∀ p ∈ P, ∀ q ∈ P, d p ⊆ d q → a p ⊆ a q)
    (obs : ∀ p ∈ P, allowed (a p)) :
    (∀ t, allowed t → ∀ b, Fixed d a P t b → Gen d a K t b) ↔ Represents d P K := by
  constructor
  · intro cover q hq
    have ok := (complement_ban d q q).mpr (List.Subset.refl _)
    obtain ⟨p,hp,_,ok',_⟩ := cover (a q) (obs q hq.1) _ ⟨q,hq.1,rfl,ok⟩
    have le := (complement_ban d q p).mp ok'
    exact ⟨p,hp,le,hq.2 p (sub hp) le⟩
  · rintro rep t _ b ⟨q,hq,rfl,ok⟩
    obtain ⟨p,hp,_,le⟩ := retained_minimal_below d sub rep hq
    exact ⟨p,hp,mono p (sub hp) q hq le,bans_downward d b p q le ok,
           fun x hx => ok x (inc q hq hx)⟩

theorem gen_iff (sub : K ⊆ P)
    (inc : ∀ p ∈ P, a p ⊆ d p)
    (mono : ∀ p ∈ P, ∀ q ∈ P, d p ⊆ d q → a p ⊆ a q)
    (obs : ∀ p ∈ P, allowed (a p)) :
    (∀ t, allowed t → ∀ b, Gen d a P t b ↔ Gen d a K t b) ↔ Represents d P K := by
  constructor
  · intro h
    apply (cover_iff d a allowed sub inc mono obs).mp
    exact fun t ht b hf => (h t ht b).mp (fixed_to_gen d a inc hf)
  · intro rep t _ b
    constructor
    · rintro ⟨q,hq,tag,ok,ok'⟩
      obtain ⟨p,hp,_,le⟩ := retained_minimal_below d sub rep hq
      exact ⟨p,hp,(mono p (sub hp) q hq le).trans tag,bans_downward d b p q le ok,ok'⟩
    · rintro ⟨p,hp,rest⟩
      exact ⟨p,sub hp,rest⟩

-- A structural proof avoids importing propext via List.mem_append.
omit [DecidableEq A] in
private theorem split_mem {x : A} {ys zs : List A} (hx : x ∈ ys ++ zs) :
    x ∈ ys ∨ x ∈ zs := by
  induction ys with
  | nil => exact .inr hx
  | cons y ys ih =>
    cases hx with
    | head => exact .inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl z => exact .inl (.tail _ z)
      | inr z => exact .inr z

theorem no_extra_iff :
    (∀ t, allowed t → ∀ b, Gen d a K t b → Fixed d a P t b) ↔ NoExtra d a allowed P K := by
  constructor
  · intro h t ht p hp ha
    obtain ⟨q,hq,eq,ok⟩ := h t ht (fun x => x ∉ d p ++ t)
      ⟨p,hp,ha,fun _ hx hn => hn (List.mem_append_left t hx),
       fun _ hx hn => hn (List.mem_append_right (d p) hx)⟩
    exact ⟨q,hq,eq,(complement_ban (fun xs : List A => xs) (d p ++ t) (d q)).mp ok⟩
  · rintro h t ht b ⟨p,hp,ha,ok,okt⟩
    obtain ⟨q,hq,eq,le⟩ := h t ht p hp ha
    refine ⟨q,hq,eq,?_⟩
    intro x hx
    rcases split_mem (le hx) with h1|h2
    · exact ok x h1
    · exact okt x h2

theorem replay_iff (sub : K ⊆ P)
    (inc : ∀ p ∈ P, a p ⊆ d p)
    (mono : ∀ p ∈ P, ∀ q ∈ P, d p ⊆ d q → a p ⊆ a q)
    (obs : ∀ p ∈ P, allowed (a p)) :
    (∀ t, allowed t → ∀ b, Fixed d a P t b ↔ Gen d a K t b) ↔
       Represents d P K ∧ NoExtra d a allowed P K := by
  have f := cover_iff d a allowed sub inc mono obs
  have g := no_extra_iff d a allowed (P:=P) (K:=K)
  constructor
  · intro h
    exact ⟨f.mp (fun t ht b => (h t ht b).mp),g.mp (fun t ht b => (h t ht b).mpr)⟩
  · exact fun h t ht b => ⟨f.mpr h.1 t ht b,g.mpr h.2 t ht b⟩

-- A single genuinely new YES from the original pool cannot be eliminated
-- just by picking a subset of seeds while keeping every original YES.
theorem cannot_replay (sub : K ⊆ P)
    (inc : ∀ p ∈ P, a p ⊆ d p)
    (mono : ∀ p ∈ P, ∀ q ∈ P, d p ⊆ d q → a p ⊆ a q)
    (obs : ∀ p ∈ P, allowed (a p))
    {t : List A} {b : A → Prop} (ht : allowed t)
    (gain : Gen d a P t b) (old : ¬ Fixed d a P t b) :
    ¬ (∀ s, allowed s → ∀ c, Fixed d a P s c ↔ Gen d a K s c) := by
  intro heq
  have rep := ((replay_iff d a allowed sub inc mono obs).mp heq).1
  have hgen := (gen_iff d a allowed sub inc mono obs).mpr rep
  exact old ((heq t ht b).mpr ((hgen t ht b).mp gain))

#print axioms cannot_replay
#print axioms cover_iff
#print axioms gen_iff
#print axioms no_extra_iff
#print axioms replay_iff
end Coverage
