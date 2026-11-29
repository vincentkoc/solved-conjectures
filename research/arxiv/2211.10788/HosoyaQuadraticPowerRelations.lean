import HosoyaGoldenUnitExponents

/-! Exact power relations between the two quadratic torus ratios. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses

private theorem phi_nz : phi ≠ 0 := by
  intro h
  exact Real.goldenRatio_ne_zero (by rw [←real_phi,h,map_zero])

private theorem B_nz : B ≠ 0 := by
  obtain ⟨f,_,fb,_,_⟩ := place_eleven
  intro h
  exact fb (by rw [h,map_zero])

private theorem A_formula : A = -(phi^2)⁻¹ := by
  rw [neg_eq_neg_one_mul ((phi^2)⁻¹)]
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 phi_nz)).mpr
  have sq : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  unfold A
  linear_combination (phi-1)*sq

private theorem A_real : |realPlace A|⁻¹ = Real.goldenRatio^2 := by
  rw [A_formula,map_neg,map_inv₀,map_pow,real_phi,abs_neg,abs_of_nonneg (by positivity),inv_inv]

private theorem magnitude {w : Golden} {n i : ℕ} (hn : 0 < n) (h : w^n=A^i) : n ∣ 2*i := by
  let z := if realPlace w < 0 then -w⁻¹ else w⁻¹
  have eq : realPlace z = |realPlace w|⁻¹ := by
    by_cases neg : realPlace w < 0
    · simp [z,neg,abs_of_neg neg]
    · simp [z,neg,abs_of_nonneg (le_of_not_gt neg)]
  have orig := congrArg (fun x : Golden => |realPlace x|⁻¹) h
  simp only [map_pow,abs_pow,←inv_pow,A_real] at orig
  apply phi_exponent_dvd (z:=z) hn (eq ▸ inv_nonneg.mpr (abs_nonneg _))
  apply realPlace.injective
  change realPlace (z^n)=realPlace (phi^(2*i))
  rw [map_pow,map_pow,eq,real_phi,pow_mul]
  exact orig

private theorem parity {w : Golden} {n i : ℕ} (even : Even n) (h : w^n=A^i) : Even i := by
  rcases Nat.even_or_odd i with he|ho
  · exact he
  have lhs := even.pow_nonneg (realPlace w)
  have eq := congrArg realPlace h
  rw [map_pow,map_pow] at eq
  have neg : realPlace A < 0 := by rw [A,map_sub,map_ofNat,real_phi]; linarith [Real.goldenRatio_lt_two]
  exact False.elim ((ho.pow_neg neg).not_ge (eq ▸ lhs))

/-- In Q(√5), A^i B^j has an nth root exactly when n divides j and 2i, and even n requires even i. -/
theorem power_relation_iff {n : ℕ} (hn : 0<n) (i j : ℕ) :
    (∃ z : Golden, z^n=A^i*B^j) ↔ n ∣ j ∧ n ∣ 2*i ∧ (Even n → Even i) := by
  constructor
  · rintro ⟨z,h⟩
    have dj := target_exponent_dvd h
    obtain ⟨b,rfl⟩ := dj
    have hz : (z/B^b)^n=A^i := by
      rw [div_pow,h,←pow_mul,mul_comm b n,mul_div_cancel_right₀ _ (pow_ne_zero _ B_nz)]
    exact ⟨dvd_mul_right .., magnitude hn hz,fun e => parity e hz⟩
  · rintro ⟨⟨b,hb⟩,⟨a,ha⟩,par⟩
    have sign : ((-1:Golden)^i)^n=(-1)^i := by
      rcases Nat.even_or_odd n with he|ho
      · rw [(par he).neg_one_pow,one_pow]
      · rw [←pow_mul,mul_comm i n,pow_mul,ho.neg_one_pow]
    have ap : A^i=(-1)^i*(phi^(2*i))⁻¹ := by
      rw [A_formula,neg_eq_neg_one_mul ((phi^2)⁻¹),mul_pow,inv_pow,←pow_mul]
    refine ⟨(-1)^i*(phi^a)⁻¹*B^b,?_⟩
    rw [mul_pow,mul_pow,sign,inv_pow,←pow_mul,←pow_mul,mul_comm a n,←ha,mul_comm b n,←hb,ap]

#print axioms power_relation_iff
end Arxiv.«2211.10788».HosoyaRadicalClasses
