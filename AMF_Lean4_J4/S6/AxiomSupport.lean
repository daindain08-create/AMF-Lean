import Coverage

/- One goal. Candidate IDs, canonical axiom lists and fixed output menus
   are parameters. The lemmas do not certify the measured Lean dependencies.
   Compile with Selection.lean (S1/lean) and Coverage.lean (S4) on LEAN_PATH. -/
namespace AxiomSupport
open Selection Coverage
universe u v
variable {I : Type u} {A : Type v}
variable (d a : I → List A) (W : I → List A → List A → Prop)
variable {P K : List I}

/-- An output from a retained seed at exact profile t avoids the given ban. -/
def Generated (K : List I) (t : List A) (b : A → Prop) : Prop :=
  ∃ p ∈ K, ∃ H, W p t H ∧ ∀ x ∈ H, ¬ b x

/-- Cover all old positives at the observed profiles. -/
def Covers (P K : List I) : Prop :=
  ∀ q ∈ P, ∀ b, Fixed d a P (a q) b → Generated W K (a q) b

variable [DecidableEq A]

/-- All retained sets coincide for the two tasks, even away from optimality.
    Table 2 uses axiom bans without exact profiles. The new task uses exact
    profiles and arbitrary monitored bans, but asks only for old positives. -/
theorem cover_iff_axiom_bans
    (sub : K ⊆ P)
    (inc : ∀ q ∈ P, a q ⊆ d q)
    (grow : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a p ⊆ a q)
    (attain : ∀ p ∈ P, ∀ q ∈ P, a p ⊆ a q → W p (a q) (a q)) :
    Covers d a W P K ↔
    (∀ b, (∃ q ∈ P, Admissible a b q) ↔ ∃ p ∈ K, Admissible a b p) := by
  constructor
  · intro cov b
    constructor
    · rintro ⟨q,hq,good⟩
      obtain ⟨p,hp,H,hw,_⟩ := cov q hq (fun _ => False)
        ⟨q,hq,rfl,fun _ _ h => h⟩
      exact ⟨p,hp,bans_downward a b p q (grow p (sub hp) q hq H hw) good⟩
    · rintro ⟨p,hp,good⟩
      exact ⟨p,sub hp,good⟩
  · rintro safe _ _ b ⟨q,hq,eq,good⟩
    rw [← eq]
    obtain ⟨p,hp,hb⟩ := (safe (fun x => x ∉ a q)).mp
      ⟨q,hq,(complement_ban a q q).mpr (List.Subset.refl _)⟩
    exact ⟨p,hp,a q,attain p (sub hp) q hq ((complement_ban a q p).mp hb),
           fun x hx => good x (inc q hq hx)⟩

/-- Under the same hypotheses, represent every distinct minimal axiom set. -/
theorem cover_iff_represents
    (sub : K ⊆ P)
    (inc : ∀ q ∈ P, a q ⊆ d q)
    (grow : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a p ⊆ a q)
    (attain : ∀ p ∈ P, ∀ q ∈ P, a p ⊆ a q → W p (a q) (a q)) :
    Covers d a W P K ↔ Represents a P K :=
  (cover_iff_axiom_bans d a W sub inc grow attain).trans
    (preserves_iff_represents a sub)

omit [DecidableEq A] in
/-- When every output also includes its profile, every covering selection
    gives exactly the same answers on observed profiles, for every ban. -/
theorem answer_iff
    (sub : K ⊆ P)
    (grow : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a p ⊆ a q)
    (attain : ∀ p ∈ P, ∀ q ∈ P, a p ⊆ a q → W p (a q) (a q))
    (keeps : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a q ⊆ H)
    (cov : Covers d a W P K) (q : I) (hq : q ∈ P) (b : A → Prop) :
    Generated W K (a q) b ↔ Admissible a b q := by
  constructor
  · rintro ⟨p,hp,H,hw,ok⟩ x hx
    exact ok x (keeps p (sub hp) q hq H hw hx)
  · intro ok
    obtain ⟨p,hp,H,hw,_⟩ := cov q hq (fun _ => False)
      ⟨q,hq,rfl,fun _ _ h => h⟩
    exact ⟨p,hp,a q,attain p (sub hp) q hq (grow p (sub hp) q hq H hw),ok⟩

/-- For such a selection a class has some new YES exactly when the old
    class lacks a support contained in its profile. If a p ⊆ d p throughout
    the pool, containment here is set equality. -/
theorem change_iff
    (sub : K ⊆ P)
    (grow : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a p ⊆ a q)
    (attain : ∀ p ∈ P, ∀ q ∈ P, a p ⊆ a q → W p (a q) (a q))
    (keeps : ∀ p ∈ P, ∀ q ∈ P, ∀ H, W p (a q) H → a q ⊆ H)
    (cov : Covers d a W P K) (q : I) (hq : q ∈ P) :
    (∃ b, Generated W K (a q) b ∧ ¬ Fixed d a P (a q) b) ↔
      ¬ ∃ r ∈ P, a r = a q ∧ d r ⊆ a q := by
  have ans := answer_iff d a W sub grow attain keeps cov q hq
  constructor
  · rintro ⟨b,fresh,old⟩ ⟨r,hr,eq,le⟩
    exact old ⟨r,hr,eq,fun x hx => (ans b).mp fresh x (le hx)⟩
  · intro absent
    refine ⟨fun x => x ∉ a q, (ans _).mpr (fun _ hx nh => nh hx), ?_⟩
    rintro ⟨r,hr,eq,good⟩
    exact absent ⟨r,hr,eq,(complement_ban (fun x : List A => x) (a q) (d r)).mp good⟩

#print axioms change_iff
#print axioms cover_iff_axiom_bans
#print axioms cover_iff_represents
#print axioms answer_iff
end AxiomSupport
