import ThetaNegativeDivisorRows
import ThetaPrimeSupportEnvelope

/-! Signed mass remaining after removing all triangle rows supported on a given prime set. -/
namespace Arxiv.«2501.03234».ThetaRemainingNegativeRows
open Finset Real ThetaNegativeDivisorRows ThetaPrimeSupportEnvelope ThetaCotangentTriangle
open ThetaDivisorLogMean
noncomputable section

def inside (p : ℕ) (P : Finset ℕ) := (range (p/2)).filter (fun j => (2*j+1).primeFactors⊆P)
def outside (p : ℕ) (P : Finset ℕ) := (range (p/2)).filter (fun j => ¬(2*j+1).primeFactors⊆P)

theorem inside_cost {p : ℕ} {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) :
    ∑ j∈inside p P,|row p j|≤2*(p:ℝ)*logMass (envelope P p) := by
  apply le_trans _ (divisor_cost (p:=p) (positive hP p))
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => abs_nonneg _)
  intro j hj
  obtain ⟨hj,hs⟩ := mem_filter.mp hj
  have h := mem_range.mp hj
  exact mem_filter.mpr ⟨hj,captures (by omega) (by omega) hs⟩

theorem negative {p : ℕ} [Fact p.Prime] (hp : p%2=1) (hp₀ : 36≤p)
    (hS : (S p:ℝ)≤p*log (p:ℝ)/100) : lowerTriangle p≤ -(p:ℝ)*log p/256 := by
  have hpos : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h6 : 2*log 6≤log (p:ℝ) := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (show 0<(6:ℝ)^2 by positivity)
      (show (6:ℝ)^2≤p by exact_mod_cast hp₀)
  have hC : (1:ℝ)/32≤3/(4*π^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2]
  have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h₀ := S_sub_lowerTriangle_log hp
  rw [log_div hpos.ne' (by norm_num)] at h₀
  have h₁ : (1:ℝ)/32*p*(log p/2)≤(S p:ℝ)-lowerTriangle p := by
    apply le_trans _ h₀
    gcongr
    linarith only [h6]
  nlinarith only [hS,h₁,mul_nonneg hpos.le hl]

theorem remaining {p y : ℕ} [Fact p.Prime] (hp : p%2=1) (hp₀ : 36≤p)
    (hS : (S p:ℝ)≤p*log (p:ℝ)/100) {P : Finset ℕ} (hP : ∀ q∈P,q.Prime)
    (hy : 0<y) (hlog : 1≤log (y:ℝ)) (hcover : P.card*log (p:ℝ)≤(y:ℝ))
    (hbudget : 476*(log (y:ℝ))^2≤log (p:ℝ)/512) :
    ∑ j∈outside p P,row p j≤ -(p:ℝ)*log p/512 := by
  have hpos : 0<p := by omega
  have hM := (ThetaDivisorBudget.bounds (positive hP p) hy ((log_bound hP hpos).trans hcover) hlog).2
  have hA := (abs_sum_le_sum_abs (fun j => row p j) (inside p P)).trans (inside_cost hP)
  have hA' := (abs_le.mp hA).1
  have hT := negative hp hp₀ hS
  rw [total,←sum_filter_add_sum_filter_not (range (p/2)) (fun j => (2*j+1).primeFactors⊆P)] at hT
  change (∑ j∈inside p P,row p j)+(∑ j∈outside p P,row p j)≤ _ at hT
  nlinarith only [hA',hT,mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg p (α:=ℝ)),
    mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg p (α:=ℝ))]

#print axioms negative
#print axioms remaining
end
end Arxiv.«2501.03234».ThetaRemainingNegativeRows
