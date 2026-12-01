import PoissonPlaneMultiplicity

/-! A common proper power in the leading coefficient of a nonlinear catalog coordinate. -/

set_option pp.fullNames true

open Polynomial UniqueFactorizationMonoid
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem power_from_multiplicities {a : K[X]} (ha : a ≠ 0) {q : ℕ}
    (h : ∀ p : K[X], Irreducible p → q ∣ multiplicity p a) :
    ∃ (c : K) (t : K[X]), c ≠ 0 ∧ a = C c * t^q := by
  classical
  let s := normalizedFactors a
  let t := ∏ p ∈ s.toFinset, p^(s.count p / q)
  have pow : t^q = s.prod := by
    rw [Finset.prod_multiset_count]
    dsimp only [t]
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have mem : p ∈ normalizedFactors a := Multiset.mem_toFinset.mp hp
    have irr := irreducible_of_normalized_factor p mem
    have div := h p irr
    rw [multiplicity_eq_count_normalizedFactors irr ha,normalize_normalized_factor p mem] at div
    rw [←pow_mul,Nat.div_mul_cancel div]
  obtain ⟨u,hu⟩ := prod_normalizedFactors ha
  have cu := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr
    (isUnit_iff_degree_eq_zero.mp u.isUnit).le)
  refine ⟨(u : K[X]).coeff 0,t,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at cu
    exact u.ne_zero cu
  · rw [←cu,pow,mul_comm,hu]

theorem original_leading_power (φ : Plane K →ₐ[K] Plane K) (hφ : IsPoissonEndomorphism φ) :
    let F := coords (φ (MvPolynomial.X (.inl 0)))
    1 < F.natDegree → ∃ (q : ℕ) (c : K) (t : K[X]),
      q.Prime ∧ q ∣ F.natDegree ∧ c ≠ 0 ∧ F.leadingCoeff = C c * t^q := by
  dsimp only
  let F := coords (φ (MvPolynomial.X (.inl 0)))
  let G := coords (φ (MvPolynomial.X (.inr 0)))
  intro hd
  change 1 < F.natDegree at hd
  have h : jacobian F G = 1 := by
    dsimp only [F,G]
    rw [←coords_bracket,(isPoissonEndomorphism_one_iff φ).mp hφ,map_one]
  obtain ⟨q,qp,qd,all⟩ := multiplicity_obstruction h hd
  obtain ⟨c,t,cn,eq⟩ := power_from_multiplicities
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega))) all
  exact ⟨q,c,t,qp,qd,cn,eq⟩

#print axioms Arxiv.«math.0608009».LeadingCoordinates.power_from_multiplicities
#print axioms Arxiv.«math.0608009».LeadingCoordinates.original_leading_power

end Arxiv.«math.0608009».LeadingCoordinates
