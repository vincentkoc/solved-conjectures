import ThetaAspectColumns
import ThetaContractedThetaRows
import ThetaUniformNumeratorColumns

/-! Delete all small odd numerators from the geometrically restricted theta sum. -/
namespace Arxiv.«2501.03234».ThetaSmallNumeratorMass
open Finset Real Filter ThetaCotangentTriangle ThetaReciprocalCutoff ThetaContractedThetaRows
open ThetaAspectColumns ThetaNumeratorColumnAggregate ThetaBourgainGaraev
open ThetaUniformNumeratorColumns (cost)
noncomputable section

def term (p Y k : ℕ) := weight p (2*k+1)*
  (∑ j∈Ico (first Y k) (p/2),weight p (2*j+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ))/(p:ℝ)
def low (p Y K : ℕ) := 2*∑ k∈range (min K (p/2)),term p Y k
def high (p Y K : ℕ) := 2*∑ k∈Ico (min K (p/2)) (p/2),term p Y k

theorem decompose {Y : ℕ} (hY : 0<Y) (p K : ℕ) : retained p Y=low p Y K+high p Y K := by
  unfold low high
  rw [←mul_add,sum_range_add_sum_Ico _ (min_le_right ..)]
  unfold retained term start
  have ht := ThetaAspectColumns.transpose hY (p/2) 0 (fun j k =>
    weight p (2*j+1)*(weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)))
  simp only [Nat.Ico_zero_eq_range,Nat.zero_max] at ht
  conv_lhs => enter [2,2,j]; rw [mul_sum]
  rw [ht]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro k _
  simp_rw [mul_sum,sum_div]
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  ring

theorem term_eq {p Y : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y) (k : ℕ) :
    term p Y k=weight p (2*k+1)*column p k (first Y k) := by
  unfold term column
  rw [mul_div_assoc]
  congr 2
  apply sum_congr rfl;intro j hj
  have hj' := (mem_Ico.mp hj).2
  have hk := (first_gt hY k).trans_le (mem_Ico.mp hj).1
  unfold ThetaShortReciprocalBlocks.sgn
  rw [quotient_eq_reciprocal hp (by omega) (by omega) (by omega) (by omega)]

theorem uniform (estimate : InitialSumEstimate) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y K : ℕ,0<Y →
    |low p Y K|≤2*p*A*cost p*(harmonic (min K (p/2)):ℝ) := by
  obtain ⟨A,hA,ha⟩ := ThetaUniformNumeratorColumns.original estimate
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with p H
  intro hp ho Y K hY
  let : Fact p.Prime := ⟨hp⟩
  let N := min K (p/2)
  have hn : N≤p/2 := min_le_right ..
  have hcost : 0≤A*cost p :=
    (abs_nonneg _).trans (H (Nat.odd_iff.mp ho) 0 (by have := hp.two_le;omega) 1 (by decide))
  have one (k : ℕ) (hk : k∈range N) : |term p Y k|≤weight p (2*k+1)*(A*cost p) := by
    have hkp := (mem_range.mp hk).trans_le hn
    rw [term_eq (Nat.odd_iff.mp ho) hY,abs_mul,abs_of_nonneg (weight_pos (by omega) (by omega)).le]
    exact mul_le_mul_of_nonneg_left (H (Nat.odd_iff.mp ho) k hkp _ (Nat.zero_lt_of_lt (first_gt hY k)))
      (weight_pos (by omega) (by omega)).le
  change |2*∑ k∈range N,term p Y k|≤_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum one)
  rw [←sum_mul] at hh
  calc _ ≤ 2*((p:ℝ)*harmonic N*(A*cost p)) := by
           exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (weight_mass hn) hcost)) (by norm_num)
       _ = _ := by ring

#print axioms term_eq
#print axioms decompose
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaSmallNumeratorMass
