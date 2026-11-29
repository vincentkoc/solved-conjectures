import ThetaPrimeLawFibres

/-! Finite-class quadratic contraction and the optimal common centre. -/
namespace Arxiv.«2501.03234».ThetaClassTestVariance
open Finset Filter Topology Set MeasureTheory ThetaNaturalPrimeMeans ThetaPrimeLawFibres ThetaProfiniteUnits
noncomputable section
variable (q : ℕ) [NeZero q]

theorem center (v : (ZMod q)ˣ → ℝ) (c : ℝ) :
    average q (fun u => (v u-average q v)^2) ≤ average q (fun u => (v u-c)^2) := by
  classical
  let a := average q v
  have hq : (q.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have zero : (∑ u,(v u-a))=0 := by
    rw [sum_sub_distrib];simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    change (∑ u,v u)-(q.totient:ℝ)*((∑ u,v u)/(q.totient:ℝ))=0;field_simp <;> ring
  have eq (x : ℝ) : (x-c)^2=(x-a)^2+2*(a-c)*(x-a)+(a-c)^2 := by ring
  unfold ThetaPrimeLawFibres.average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ∑ u,(v u-a)^2 ≤ _
  simp_rw [eq (v _)];rw [sum_add_distrib,sum_add_distrib,←mul_sum,zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem jensen (hAP : ProgressionMangoldt) {e : G → ℝ} (I : Integrable e haar)
    (J : Integrable (fun x => e x^2) haar) (u : (ZMod q)ˣ) :
    (localMean q e u)^2 ≤ localMean q (fun x => e x^2) u := by
  let a := localMean q e u
  let s := cell q u
  let t := (q.totient:ℝ)
  have ht : 0 < t := by dsimp [t];exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h : 0 ≤ t*(∫ x in s,(e x-a)^2 ∂haar) := mul_nonneg ht.le (integral_nonneg fun x => sq_nonneg _)
  have eq (x : G) : (e x-a)^2=e x^2-(2*a)*e x+a^2 := by ring
  simp_rw [eq] at h
  have i : IntegrableOn e s haar := I.integrableOn
  have j : IntegrableOn (fun x => e x^2) s haar := J.integrableOn
  have js : IntegrableOn (fun x => e x^2-2*a*e x) s haar := j.sub (i.const_mul (2*a))
  rw [integral_add js (integrable_const (a^2)),
    integral_sub j (i.const_mul (2*a)),integral_const_mul,
    setIntegral_const,smul_eq_mul,show haar.real s=1/t from mass q hAP u] at h
  have z : t*((1/t)*a^2)=a^2 := by field_simp
  have A : t*(∫ x in s,e x ∂haar)=a := rfl
  change a^2 ≤ t*(∫ x in s,e x^2 ∂haar)
  nlinarith only [h,z,congrArg (fun y : ℝ => 2*a*y) A]

theorem project (hAP : ProgressionMangoldt) {e : G → ℝ} (I : Integrable e haar)
    (J : Integrable (fun x => e x^2) haar) :
    average q (fun u => (localMean q e u)^2) ≤ ∫ x,e x^2 ∂haar := by
  rw [←integrate q J];unfold ThetaPrimeLawFibres.average
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => jensen q hAP I J u) (Nat.cast_nonneg _)

#print axioms center
#print axioms jensen
#print axioms project
end
end Arxiv.«2501.03234».ThetaClassTestVariance
