import ThetaCommonFactorBudget
import ThetaCoordinateRestriction

/-! Removing large common factors uniformly from a signed masked cotangent cone. -/
namespace Arxiv.«2501.03234».ThetaReducedPairCost
open Finset Real ThetaCoordinateRestriction ThetaCotangentTriangle ThetaReciprocalCutoff
open ThetaContractedThetaRows (start)
open ThetaCommonFactorBudget (w)
noncomputable section

def clipped (p Y G : ℕ) (R C : Finset ℕ) := ∑ j∈R,∑ k∈range (start j Y),
    if k∈C ∧ Nat.gcd (2*j+1) (2*k+1)≤G then cell p j k else 0

theorem cell_bound {p j k : ℕ} (hj : j<p/2) (hk : k<p/2) :
    |cell p j k|≤2*(p:ℝ)*(w j*w k) := by
  let u := 2*j+1
  let v := 2*k+1
  have hu : 0<u := by dsimp [u];omega
  have hv : 0<v := by dsimp [v];omega
  have hun : u<p := by dsimp [u];omega
  have hvn : v<p := by dsimp [v];omega
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr (hu.trans hun)
  have hsg : |(reciprocalSign p u v:ℝ)|=1 := by unfold reciprocalSign;split_ifs <;> norm_num
  change |2/(p:ℝ)*weight p u*(weight p v*(reciprocalSign p u v:ℝ))|≤_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0≤2/(p:ℝ) by positivity),
    abs_of_nonneg (weight_pos hu hun).le,abs_of_nonneg (weight_pos hv hvn).le,hsg,mul_one]
  calc _ ≤ 2/(p:ℝ)*(p/u)*(p/v) := by
           exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_le hu hun) (by positivity))
             (weight_le hv hvn) (weight_pos hv hvn).le (by positivity)
       _ = _ := by change _=2*(p:ℝ)*((u:ℝ)⁻¹*(v:ℝ)⁻¹);field_simp

theorem finite {p Y G : ℕ} (hY : 0<Y) (hG : 0<G) {R : Finset ℕ}
    (hR : R⊆range (p/2)) (C : Finset ℕ) :
    |mass p Y R C-clipped p Y G R C|≤2*(p:ℝ)*(harmonic p:ℝ)^2/G := by
  let f := fun j k : ℕ => if G<Nat.gcd (2*j+1) (2*k+1) then w j*w k else 0
  have hf (j k : ℕ) : 0≤f j k := by dsimp [f,w];split_ifs <;> positivity
  let t := fun j k : ℕ => if k∈C ∧ G<Nat.gcd (2*j+1) (2*k+1) then cell p j k else 0
  have he : mass p Y R C-clipped p Y G R C=∑ j∈R,∑ k∈range (start j Y),t j k := by
    unfold mass clipped row
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro j _
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro k _
    dsimp only [t]
    by_cases hc : k∈C <;> by_cases hg : G<Nat.gcd (2*j+1) (2*k+1) <;> simp [hc,hg,not_lt.mp,not_le_of_gt] at *
  have rowBound (j : ℕ) (hj : j∈R) :
      |∑ k∈range (start j Y),t j k|≤2*(p:ℝ)*∑ k∈range (p/2),f j k := by
    have hj' := mem_range.mp (hR hj)
    have hK := ((ThetaContractedOddIndices.edges hY j).2.1).trans hj'.le
    apply (abs_sum_le_sum_abs ..).trans
    rw [mul_sum]
    apply (sum_le_sum (g:=fun k => 2*(p:ℝ)*f j k) _).trans
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hK) (fun k _ _ => mul_nonneg (by positivity) (hf j k))
    · intro k hk
      have hk' := (mem_range.mp hk).trans_le hK
      dsimp only [t,f]
      by_cases hg : G<Nat.gcd (2*j+1) (2*k+1)
      · by_cases hc : k∈C
        · simpa [hc,hg] using cell_bound hj' hk'
        · simp only [hc,false_and,ite_false,abs_zero,hg,ite_true];unfold w;positivity
      · simp [hg]
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum rowBound).trans _)
  rw [←mul_sum,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (ThetaCommonFactorBudget.square (p:=p) hG)
  apply sum_le_sum_of_subset_of_nonneg hR
  exact fun j _ _ => sum_nonneg (fun k _ => hf j k)

#print axioms cell_bound
#print axioms finite
end
end Arxiv.«2501.03234».ThetaReducedPairCost
