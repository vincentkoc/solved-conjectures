import Green35SidonSamplingPairs

/-! Simultaneous independent rounding with an explicit failure budget. -/
namespace Green35SidonRounding
open Finset Green35Sidon Polynomial

private theorem tilt_bounds {δ : ℝ} (hd : 0<δ) :
    let v := Real.log (1+δ)
    0<v ∧ v≤δ ∧ δ*(1-δ) ≤ 1-(1+δ)⁻¹ ∧ 1-(1+δ)⁻¹≤v := by
  dsimp only
  have p : 0<1+δ := by linarith
  refine ⟨Real.log_pos (by linarith),by simpa using Real.log_le_sub_one_of_pos p,?_,
    Real.one_sub_inv_le_log_of_pos p⟩
  rw [show 1-(1+δ)⁻¹=δ/(1+δ) by field_simp;ring,le_div_iff₀ p]
  nlinarith [pow_pos hd 3]

/-- A nonnegative polynomial supplies the inclusion probabilities on the first
`N` integers. Success gives one set satisfying every sum constraint at once. -/
theorem round_polynomial (N G : ℕ) (P : ℝ[X]) {δ T : ℝ} (hd : 0<δ) (dh : δ≤1/2)
    (pos : ∀ i, 0≤P.coeff i) (site : ∀ i<N, P.coeff i≤1)
    (total : ∑ i ∈ range N, P.coeff i = T)
    (cap : ∀ z, (P^2).coeff z≤(1-δ)^2*G)
    (budget : Real.exp (-(δ^2)*T) + (2*N:ℝ)*Real.exp (-(δ^2)*G/4)<1) :
    ∃ S ⊆ range N, (1-2*δ)*T < S.card ∧ ∀ z, (fiber S z).card≤G := by
  classical
  let U := range N
  let p := P.coeff
  let v := Real.log (1+δ)
  have ⟨vp,vd,elo,lvl⟩ := tilt_bounds hd
  change 0<v at vp
  change v≤δ at vd
  change 1-(1+δ)⁻¹≤v at lvl
  have expv : Real.exp v = 1+δ := Real.exp_log (by linarith)
  have hp : ∀ i∈U, p i ∈ Set.Icc 0 1 := fun i hi => ⟨pos i,site i (mem_range.mp hi)⟩
  have tp : 0≤T := total ▸ sum_nonneg (fun i _ => pos i)
  let low (S : Finset ℕ) := Real.exp ((-v)*(groupCount U (fun i=>{i}) S:ℝ)+v*((1-2*δ)*T))
  let high (z : ℕ) (S : Finset ℕ) := Real.exp (v*(groupCount (edges U z) ends S:ℝ)-v*G/2)
  have low_mean : expect U p low ≤ Real.exp (-(δ^2)*T) := by
    have m := matching_mgf U p hp U (fun i => {i})
      (fun i hi => singleton_subset_iff.mpr hi) (fun _ _ _ _ neq => disjoint_singleton.mpr neq)
      (-v) (v*((1-2*δ)*T))
    apply m.trans (Real.exp_le_exp.mpr ?_)
    simp only [prod_singleton,p,U,total,Real.exp_neg,expv]
    have lo : v*(1-2*δ) ≤ δ*(1-2*δ) := mul_le_mul_of_nonneg_right vd (by linarith)
    have root : (1+δ)⁻¹-1+v*(1-2*δ) ≤ -(δ^2) := by linarith only [elo,lo]
    linarith only [mul_le_mul_of_nonneg_right root tp]
  have high_mean (z : ℕ) : expect U p (high z) ≤ Real.exp (-(δ^2)*G/4) := by
    have m := matching_mgf U p hp (edges U z) ends (fun _ he => ends_sub he)
      (pair_matching U z) v (-(v*G/2))
    apply m.trans (Real.exp_le_exp.mpr ?_)
    rw [expv]
    let Y := ∑ e ∈ edges U z, ∏ i ∈ ends e, p i
    have bound : 2*Y ≤ (1-δ)^2*G := (pair_mean_le_square U z P pos).trans (cap z)
    change (1+δ-1)*Y+ -(v*G/2) ≤ _
    have dvl := elo.trans lvl
    have R : δ*(1-δ)^2-δ*(1-δ) ≤ -(δ^2)/2 := by
      nlinarith only [mul_nonneg (sq_nonneg δ) (show 0≤1/2-δ by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left bound hd.le,
      mul_le_mul_of_nonneg_right dvl (Nat.cast_nonneg G),
      mul_le_mul_of_nonneg_right R (Nat.cast_nonneg G)]
  let phi (S : Finset ℕ) := low S + ∑ z ∈ range (2*N), high z S
  have good : expect U p phi < 1 := by
    rw [show expect U p phi = _ from expect_add U p low (fun S => ∑ z ∈ range (2*N), high z S),
      expect_sum]
    apply lt_of_le_of_lt _ budget
    apply add_le_add low_mean
    calc _ ≤ ∑ _z ∈ range (2*N), Real.exp (-(δ^2)*G/4) :=
           sum_le_sum (fun z _ => high_mean z)
         _ = _ := by simp
  obtain ⟨S,sub,ok⟩ := exists_potential_lt_one hp phi good
  have sumpos : 0 ≤ ∑ z ∈ range (2*N), high z S :=
    sum_nonneg (fun z _ => (Real.exp_pos _).le)
  have size : groupCount U (fun i => {i}) S = S.card := by
    unfold groupCount
    congr 1
    ext i
    simp only [mem_filter,singleton_subset_iff]
    exact and_iff_right_of_imp (fun h => sub h)
  have small : low S < 1 := (le_add_of_nonneg_right sumpos).trans_lt ok
  have x := Real.exp_lt_one_iff.mp small
  rw [size] at x
  refine ⟨S,sub,by nlinarith only [x,vp],?_⟩
  intro z
  by_cases hz : z<2*N
  · have s := single_le_sum (fun j (_ : j∈range (2*N)) => (Real.exp_pos _ : 0<high j S).le)
        (mem_range.mpr hz)
    have q : high z S<1 := s.trans_lt ((le_add_of_nonneg_left (Real.exp_pos _ : 0<low S).le).trans_lt ok)
    have h := Real.exp_lt_one_iff.mp q
    rw [occupied_pairs sub z] at h
    have lt : (2:ℝ)*(edges S z).card<G := by nlinarith only [vp,h]
    have c : 2*(edges S z).card<G := by exact_mod_cast lt
    have := fiber_le_pairs S z
    omega
  · have empty : fiber S z=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨mem,eq⟩ := mem_filter.mp he
      obtain ⟨ha,hb⟩ := mem_product.mp mem
      have a := mem_range.mp (sub ha)
      have b := mem_range.mp (sub hb)
      omega
    simp [empty]

#print axioms round_polynomial
end Green35SidonRounding
