import ThetaRemainingNegativeRows

/-! A negative row must clear a reciprocal threshold to count towards the prime-support obstruction. -/
namespace Arxiv.«2501.03234».ThetaBiasedDenominators
open Finset Real ThetaNegativeDivisorRows ThetaRemainingNegativeRows
noncomputable section

def threshold (p j : ℕ) : ℝ := (p:ℝ)/2048/(2*(j:ℝ)+1)
def biased (p j : ℕ) : Prop := row p j< -threshold p j
noncomputable instance (p j : ℕ) : Decidable (biased p j) := Classical.propDecidable _

private theorem threshold_nonneg (p j : ℕ) : 0≤threshold p j := by unfold threshold;positivity

theorem threshold_total {p : ℕ} (hp : 2≤p) (hlog : 1≤log (p:ℝ)) :
    ∑ j∈range (p/2),threshold p j≤p*log (p:ℝ)/1024 := by
  have ho : ∑ j∈range (p/2),((2*(j:ℝ)+1))⁻¹≤(harmonic (p/2):ℝ) := by
    rw [show (harmonic (p/2):ℝ)=∑ j∈range (p/2),((j:ℝ)+1)⁻¹ by simp [harmonic]]
    apply sum_le_sum;intro j _
    exact inv_anti₀ (by positivity) (by linarith only [Nat.cast_nonneg j (α:=ℝ)])
  have hH : (harmonic (p/2):ℝ)≤1+log (p:ℝ) := by
    apply (harmonic_le_one_add_log _).trans
    gcongr
    · exact_mod_cast (show 0<p/2 by omega)
    · exact_mod_cast Nat.div_le_self p 2
  calc _ = (p:ℝ)/2048*∑ j∈range (p/2),(2*(j:ℝ)+1)⁻¹ := by
         rw [mul_sum];apply sum_congr rfl;intro j _;unfold threshold;ring
       _ ≤ (p:ℝ)/2048*(1+log (p:ℝ)) := mul_le_mul_of_nonneg_left (ho.trans hH) (by positivity)
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg p (α:=ℝ))]

theorem strong {p : ℕ} {P : Finset ℕ} (hp : 2≤p) (hlog : 1≤log (p:ℝ))
    (h : ∑ j∈outside p P,row p j≤ -(p:ℝ)*log p/512) :
    ∑ j∈(outside p P).filter (biased p),row p j≤ -(p:ℝ)*log p/1024 := by
  let A := (outside p P).filter (fun j => ¬biased p j)
  have hA : ∑ j∈A,threshold p j≤(p:ℝ)*log p/1024 := by
    apply le_trans _ (threshold_total hp hlog)
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => threshold_nonneg p j)
    exact (filter_subset ..).trans (filter_subset ..)
  have hl : -(∑ j∈A,threshold p j)≤∑ j∈A,row p j := by
    rw [←sum_neg_distrib]
    exact sum_le_sum (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
  rw [←sum_filter_add_sum_filter_not (outside p P) (biased p)] at h
  change (∑ j∈(outside p P).filter (biased p),row p j)+(∑ j∈A,row p j)≤_ at h
  linarith only [h,hA,hl]

#print axioms threshold_total
#print axioms strong
end
end Arxiv.«2501.03234».ThetaBiasedDenominators
