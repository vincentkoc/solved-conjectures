import ThetaIndividualPrimitiveFourth
import ThetaEveryConductorLower

/-! Two-sided inverse-square mass on every sufficiently large odd conductor of the theta residual. -/
namespace Arxiv.«2501.03234».ThetaIndividualConductorEnergy
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaSpectralVariance
open ThetaConductorDecay ThetaPrimitiveSpectrum ThetaDirichletEuler ThetaConductorLayerLower
noncomputable section

private theorem odd_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ.IsPrimitive) (ho : _root_.Odd q) (hq : 1<q) (hod : χ.Odd) :
    ‖ThetaLevelCoefficients.value χ‖^2 ≤ 144*‖LFunction χ 1‖^4/((q:ℝ)*q.totient^2) := by
  have hq' := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q)
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have e : ‖ThetaLevelCoefficients.value χ‖ ≤ 12*‖LFunction χ 1‖^2/(Real.sqrt q*q.totient) := by
    rw [primitive_value χ hc (ThetaOddCharacterMean.ne_one hod) ho,odd_magnitude χ hc ho hq hod]
    have ha : 5-4*(χ 2).re ≤ 9 := by
      linarith [(abs_le.mp ((abs_re_le_norm _).trans (χ.norm_le_one (2:ZMod q)))).1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 9*‖LFunction χ 1‖^2*4*(Real.sqrt q*q.totient) := by
               gcongr;exact product_upper χ
         _ ≤ _ := by
               have hπ : 36 ≤ 12*Real.pi := by linarith [Real.pi_gt_three]
               nlinarith only [mul_le_mul_of_nonneg_right hπ
                 (show 0 ≤ ‖LFunction χ 1‖^2*(Real.sqrt q*q.totient) by positivity)]
  apply (pow_le_pow_left₀ (norm_nonneg _) e 2).trans_eq
  rw [div_pow,mul_pow (Real.sqrt q),Real.sq_sqrt hq'.le]
  ring

theorem finite {q : ℕ} [NeZero q] (ho : _root_.Odd q) (hq : 1<q) :
    ∑ u∈layer q,u.mass ≤ 144*(∑ χ∈good q,‖LFunction χ 1‖^4)/((q:ℝ)*q.totient^2) := by
  classical
  let e : {χ // χ∈good q} → Mode := fun χ => ⟨q,NeZero.pos _,χ.val,((mem_good _).mp χ.prop).2⟩
  have hi : Function.Injective e := by
    intro χ ψ h;apply Subtype.ext;simpa only [e,Mode.mk.injEq,heq_eq_eq,true_and] using h
  change (∑ u∈(good q).attach.image e,u.mass) ≤ _
  rw [sum_image hi.injOn,←sum_attach (good q) (fun χ => ‖LFunction χ 1‖^4),mul_sum,sum_div]
  apply sum_le_sum;intro χ _
  obtain ⟨hod,hpr⟩ := (mem_good _).mp χ.prop
  exact odd_bound χ.val hpr ho hq hod

theorem original : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], _root_.Odd q →
    1/(32768*(q:ℝ)^2) ≤ ∑ u∈layer q,u.mass ∧ (∑ u∈layer q,u.mass) ≤ C/(q:ℝ)^2 := by
  obtain ⟨B,hB,H⟩ := ThetaIndividualPrimitiveFourth.original
  refine ⟨144*B,by positivity,?_⟩
  filter_upwards [H,ThetaEveryConductorLower.original,eventually_gt_atTop (1:ℕ)] with q h l hq
  intro inst ho
  refine ⟨l ho,(finite ho hq).trans ?_⟩
  have hr := Nat.cast_pos (α:=ℝ).mpr (NeZero.pos q)
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right (h ho) hr.le]

#print axioms finite
#print axioms original
end
end Arxiv.«2501.03234».ThetaIndividualConductorEnergy
