import ThetaHardyFamilyLaw

/-! A finite family has a bounded fourth prime moment, for removing the cubic truncation at fixed family. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyFamilyFourth
open ThetaHardyFamilyLaw ThetaHardyBinomialResidual ThetaNaturalPrimeMeans ThetaPrimeLaw

lemma vector_fourth {n : ℕ} (z : Fin n → ℝ) : ‖z‖^4≤∑ i,z i^4 := by
  let S := ∑ i,z i^4
  have nn : 0≤S := sum_nonneg (fun i _ => by positivity)
  let t := S^(1/4:ℝ)
  have tn : 0≤t := rpow_nonneg nn _
  have eq : t^4=S := by dsimp [t];rw [←rpow_mul_natCast nn];norm_num
  rw [show (∑ i,z i^4)=t^4 from eq.symm]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 4
  apply (pi_norm_le_iff_of_nonneg tn).mpr
  intro i
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) tn (by decide : 4≠0)).mp
  rw [eq,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]
  exact single_le_sum (f:=fun j => z j^4) (fun j _ => by positivity) (mem_univ i)

lemma average {n : ℕ} (f : Fin n → ℕ → ℝ) (w : Fin n → ℝ) (X : ℕ) :
    primeMean (fun p => ∑ i,f i p/w i) X=∑ i,primeMean (f i) X/w i := by
  unfold primeMean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro i _
  rw [←sum_div]
  ring

theorem fourth (hAP : ProgressionMangoldt) {n : ℕ} (K : Fin n → ℕ) {d : Fin n → ℝ}
    (hd : ∀ i,0<d i) (w : Fin n → ℝ) : ∃ B : ℝ,0<B ∧
      ∀ᶠ X : ℕ in atTop,primeMean (fun p => maximum K d w p^4) X≤B := by
  choose D hp H using fun i => ThetaHardyBinomialResidual.fourth hAP (hd i) (K i)
  let B := ∑ i,D i/w i^4
  have nn : 0≤B := sum_nonneg (fun i _ => div_nonneg (hp i).le (by positivity))
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [(eventually_all_finset (univ : Finset (Fin n))).mpr (fun i _ => H i)] with X hx
  apply (mean_mono (fun p => vector_fourth (fun i => discrepancy (K i) (d i) p/w i)) X).trans
  simp_rw [div_pow]
  rw [average (fun i p => discrepancy (K i) (d i) p^4) (fun i => w i^4)]
  apply (le_add_of_nonneg_right zero_le_one : B≤B+1).trans'
  exact sum_le_sum (fun i hi => div_le_div_of_nonneg_right (hx i hi) (by positivity))

#print axioms fourth
end Arxiv.«2501.03234».ThetaHardyFamilyFourth
