import TauDilatedSupport

/-! # The nonvanishing density on all multiples of d -/

open Finset Filter
open scoped Topology
namespace RamanujanTau.ZeroDensity

noncomputable def dilationCount (d X : ℕ) : ℕ :=
  ((Icc 1 X).filter fun n => τ (d*n) ≠ 0).card

theorem exact_dilation_count (hs : ∀ n : ℕ, 0 < n → (τ n ≠ 0 ↔ EvenAt zeroPrimes n))
    (d X : ℕ) (hd : 0 < d) :
    dilationCount d X = nonzeroCount (X/multiplier zeroPrimes d) := by
  classical
  let b := multiplier zeroPrimes d
  have hb : 0 < b := multiplier_pos _ _
  have he : (Icc 1 X).filter (fun n => τ (d*n) ≠ 0) =
      (goodSet zeroPrimes (X/b)).image (b*·) := by
    ext n
    constructor
    · intro h
      obtain ⟨hl,hgood⟩ := mem_filter.mp h
      obtain ⟨hn,hx⟩ := mem_Icc.mp hl
      have hE := (hs _ (Nat.mul_pos hd hn)).mp hgood
      obtain ⟨k,he,hk⟩ := (dilation_support (P := zeroPrimes) (fun _ hp => hp.1) hd hn).mp hE
      change n = b*k at he
      subst n
      refine mem_image.mpr ⟨k,mem_goodSet.mpr ⟨?_,?_,hk⟩,rfl⟩
      · by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
      · exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hx)
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk,hx,he⟩ := mem_goodSet.mp hk
      have hn := Nat.mul_pos hb hk
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hn,?_⟩,(hs _ (Nat.mul_pos hd hn)).mpr ?_⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).mp hx
      · exact (dilation_support (P := zeroPrimes) (fun _ hp => hp.1) hd hn).mpr ⟨k,rfl,he⟩
  exact (congrArg card he).trans ((card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hb e)).trans
    (count_eq_good hs _).symm)

lemma floor_density (b : ℕ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => ((N/b : ℕ):ℝ)/N) atTop (𝓝 (1/(b:ℝ))) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hb)).div_const (b:ℝ)
  apply (show Tendsto (fun N : ℕ => (1-((N%b:ℕ):ℝ)/N)/b) atTop (𝓝 (1/(b:ℝ))) from by simpa using h).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hsum : ((N%b:ℕ):ℝ)+(b:ℝ)*((N/b:ℕ):ℝ) = N := by exact_mod_cast Nat.mod_add_div N b
  have hb' : (b:ℝ) ≠ 0 := by positivity
  have hN' : (N:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Dilation by d changes the nonvanishing density by the reciprocal of the squarefree
product of its zero primes of odd valuation. -/
theorem dilation_density (hs : ∀ n : ℕ, 0 < n → (τ n ≠ 0 ↔ EvenAt zeroPrimes n))
    (d : ℕ) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (dilationCount d X:ℝ)/X) atTop
      (𝓝 (density zeroPrimes / multiplier zeroPrimes d)) := by
  let b := multiplier zeroPrimes d
  have hb : 0 < b := multiplier_pos _ _
  have htop : Tendsto (fun X : ℕ => X/b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [eventually_ge_atTop (K*b)] with N hN
    exact (Nat.le_div_iff_mul_le hb).mpr hN
  have h := ((coefficient_densities hs).1.comp htop).mul (floor_density b hb)
  apply (show Tendsto (fun X : ℕ => ((nonzeroCount (X/b):ℝ)/((X/b:ℕ):ℝ))*(((X/b:ℕ):ℝ)/X))
    atTop (𝓝 (density zeroPrimes / multiplier zeroPrimes d)) from by simpa [div_eq_mul_inv,Function.comp_def,b] using h).congr'
  filter_upwards [(tendsto_atTop.mp htop 1)] with X hX
  have hpos : (((X/b:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hX)
  rw [exact_dilation_count hs d X hd]
  change _ = (nonzeroCount (X/b):ℝ)/X
  field_simp

#print axioms RamanujanTau.ZeroDensity.exact_dilation_count
#print axioms RamanujanTau.ZeroDensity.floor_density
#print axioms RamanujanTau.ZeroDensity.dilation_density
end RamanujanTau.ZeroDensity
