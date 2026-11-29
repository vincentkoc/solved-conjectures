import ThetaUniformPrimitiveFourth
import ThetaConductorLayerLower

/-! Every sufficiently large odd conductor contributes inverse-square mass to the original prime residual variance. -/
namespace Arxiv.«2501.03234».ThetaEveryConductorLower
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaSpectralVariance
open ThetaConductorDecay ThetaPrimitiveSpectrum ThetaDirichletEuler ThetaConductorLayerLower
noncomputable section

theorem finite {q : ℕ} [NeZero q] (ho : _root_.Odd q) (hq : 1<q) :
    (∑ χ∈good q,‖LFunction χ 1‖^4)/(16*(q:ℝ)*q.totient^2)≤∑ u∈layer q,u.mass := by
  classical
  let e : {χ // χ∈good q} → Mode := fun χ => ⟨q,NeZero.pos _,χ.val,((mem_good _).mp χ.prop).2⟩
  have hi : Function.Injective e := by
    intro χ ψ h;apply Subtype.ext;simpa only [e,Mode.mk.injEq,heq_eq_eq,true_and] using h
  change _≤∑ u∈(good q).attach.image e,u.mass
  rw [sum_image hi.injOn,←sum_attach (good q) (fun χ => ‖LFunction χ 1‖^4),sum_div]
  apply sum_le_sum;intro χ _
  obtain ⟨hod,hpr⟩ := (mem_good _).mp χ.prop
  change _≤‖ThetaLevelCoefficients.value χ.val‖^2
  rw [primitive_value χ.val hpr (ThetaOddCharacterMean.ne_one hod) ho,odd_magnitude χ.val hpr ho hq hod]
  have hr := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q)
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have ha : 1≤5-4*(χ.val 2).re := by linarith [(re_le_norm _).trans (χ.val.norm_le_one (2:ZMod q))]
  have hb := weight_sum_norm χ.val
  have h : ‖LFunction χ.val 1‖^2/(4*Real.sqrt q*q.totient) ≤
      (5-4*(χ.val 2).re)*‖LFunction χ.val 1‖^2*‖∑' n,ThetaDirichletEuler.weight χ.val n‖/(Real.pi*Real.sqrt q*q.totient) := by
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · calc _ = 1*‖LFunction χ.val 1‖^2*1 := by ring
           _ ≤ _ := by gcongr
    · gcongr;exact Real.pi_le_four
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
  rw [div_pow,mul_pow (4*_),mul_pow (4:ℝ),Real.sq_sqrt hr.le]
  apply le_of_eq;ring

theorem original : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],_root_.Odd q →
    1/(32768*(q:ℝ)^2)≤∑ u∈layer q,u.mass := by
  filter_upwards [ThetaUniformPrimitiveFourth.fourth,eventually_gt_atTop (1:ℕ)] with q h hq
  intro inst ho
  apply le_trans _ (finite ho hq)
  have hr := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q)
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (h ho) hr.le]

#print axioms finite
#print axioms original
end
end Arxiv.«2501.03234».ThetaEveryConductorLower
