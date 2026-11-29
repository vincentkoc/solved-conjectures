import Green53CriticalRankGeometry
import Green53CriticalFrameFrequency
import Green53ThreeZeroHammingWindow

/-! # Transferring positive frequency to the affine dimension -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem retain_mass {K n : ℕ} {P Q A : (Fin K→Frame n)→Prop}
    (impl : ∀ b,P b → Q b → A b) :
    mass P≤ mass A+fail_share K n Q := by
  rw [failure_mass,←flag_mean,←flag_mean,←flag_mean,←avg_add]
  apply avg_mono
  intro b
  by_cases hp : P b <;> by_cases hq : Q b <;> by_cases ha : A b <;> simp_all [flag]

theorem combined_failure {k : ℕ} :
    Tendsto (fun n => fail_share (k+1) n
      (fun b => exact_caps b ∧ majority_columns b k)) atTop (𝓝 0) := by
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have grow : Tendsto (fun n : ℕ => n/8) atTop atTop := tendsto_atTop.mpr (fun b =>
    eventually_atTop.mpr ⟨b*8,fun x hx => (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr hx⟩)
  have small := half.comp grow
  have mid := half.const_mul ((4*2^(2^k):ℝ)^(k+1))
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ (by
    simpa only [Function.comp_apply,add_zero,mul_zero] using small.add mid)
  filter_upwards [typical_caps (k+1)] with n cap
  have prob : fail_share (k+1) n exact_caps≤(1/2:ℝ)^(n/8) := by
    have pos : (0:ℝ)<Fintype.card (Fin (k+1)→Frame n) := by exact_mod_cast Fintype.card_pos
    have realcap : ((univ.filter fun b : Fin (k+1)→Frame n => ¬exact_caps b).card:ℝ)*2^(n/8)≤
        Fintype.card (Fin (k+1)→Frame n) := by exact_mod_cast cap
    unfold fail_share
    rw [div_pow,one_pow,div_le_div_iff₀ pos (by positivity),one_mul]
    exact realcap
  exact (combine_tests (fun _ p q => And.intro p q)).trans (add_le_add prob (upper_fraction k n))

theorem dimension_mass {k n l m : ℕ} (len : n=l+(k+1)) (room : m+m≤n) (large : cap_scale (k+1)≤n)
    (odd : n%2=1) (S : Fin (k+1)→Finset (Cube (k+1))) (w : Cube (k+1))
    (g : Fin (k+1)→Fin m→Cube (k+1)) (bal : balanced_product S)
    (half : ∀ i,2*(S i).card=Fintype.card (Cube (k+1))) (zero : ∀ i,0∈S i)
    (away : ∀ i,∀ ⦃x⦄,x∈S i → ∀ y∈S i,x+y≠w)
    (inside : ∀ i j,g i j∈S i) (onto : ∀ i,Function.Surjective (combine (g i))) :
    (((1/(2:ℝ)^(k+1))^(m+m))^(k+1)/(2^(k+1))^(k+1))^2/
      (4^(k+1)*Fintype.card (Submodule F (Cube (k+1)))) ≤
      mass (fun b : Fin (k+1)→Frame n => ∀ (c : Fin (k+1)→Cube n) (T : Finset (Cube n)),
        2*T.card<2^(n/4) → radius_dimension b c ((n+1)/2) T=n-(k+1)) +
      fail_share (k+1) n (fun b => exact_caps b ∧ majority_columns b k) := by
  let e : Cube n≃ₗ[F] Cube (k+1)×Cube l := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega)
  have pos : 0<cap_scale (k+1) := by unfold cap_scale Green53BasisHoles.hole_scale; positivity
  have one : 1≤n/cap_scale (k+1) := (Nat.le_div_iff_mul_le pos).mpr (by simpa using large)
  apply (witness_fraction len room S g bal half zero inside onto e).trans
  apply retain_mass
  rintro b ⟨f,test⟩ ⟨caps,maj⟩ c T few
  exact le_antisymm (dimension_upper maj (by omega) (by omega) c T)
    (mask_flat S w zero away e f b test caps (by omega) (by omega) c T few)

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.retain_mass
#print axioms Green53CriticalPairCodimension.combined_failure
#print axioms Green53CriticalPairCodimension.dimension_mass
