import Erdos722PartialTargetCapacity
import Erdos722CenteredPermutationTail
import Erdos722SteinerLowerDeviation

/-! A centered overlap estimate over all independently relabelled carriers. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem centered_supported_tail {T : Finset (Finset V)} (unique : uniqueThrough t T) (km : k≤m)
    (fresh : 0<(m-k-t).choose (k-t)) {s u K δ : ℝ} (ss : 0≤s) (hu : 0≤u)
    (limit : s*(M.pattern.card/((m-t).choose (k-t):ℝ))≤u)
    (coef : 0≤1/((m-k-t).choose (k-t):ℝ)-1/((m-t).choose (k-t):ℝ))
    (cost : 1+M.pattern.card*(1/((m-k-t).choose (k-t):ℝ)-1/((m-t).choose (k-t):ℝ))≤K)
    (W : Finset M.Word) (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤M.supportMean T-δ) :
    (W.card:ℝ)≤Fintype.card M.Word*exp (-s*δ+s^2*exp u*K*M.supportMean T) := by
  classical
  let G := Perm (Fin m)
  let C : ℝ := (m-t).choose (k-t)
  let P : ℝ := (m-k-t).choose (k-t)
  let f (j : M.master) (g : G) : ℝ := overlapScore M.pattern (M.candidates T j) g
  let μ (j : M.master) : ℝ := (M.candidates T j).card/C
  have cp : 0<C := by dsimp only [C];exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right km t)
  have capacity (j : M.master) : ((M.candidates T j).card:ℝ)≤M.pattern.card := by
    exact_mod_cast partial_target_size M.inner (M.candidates_unique unique j) (M.candidates_uniform T j) M.order
  have mean (j : M.master) : (∑ g,f j g)=Fintype.card G*μ j := by
    have nat := overlap_first M.inner (M.candidates_uniform T j) M.order (by simpa using km)
    simp only [Fintype.card_fin] at nat
    have first : C*(∑ g,f j g)=Fintype.card G*((M.candidates T j).card:ℝ) := by
      dsimp only [C,G,f];exact_mod_cast nat
    dsimp only [μ];rw [←mul_div_assoc,eq_div_iff cp.ne',mul_comm _ C,first]
  have var (j : M.master) : (∑ g,(f j g-μ j)^2)≤K*(Fintype.card G*μ j) := by
    have raw := centered_target_variance M.inner (M.candidates_unique unique j) (M.candidates_uniform T j)
      M.order (by simpa using km) (by simpa using fresh)
    simp only [Fintype.card_fin] at raw
    change (∑ g,(f j g-μ j)^2)≤(1+(M.candidates T j).card*(1/P-1/C))*(Fintype.card G*μ j) at raw
    have upper := mul_le_mul_of_nonneg_right (capacity j) coef
    have nonneg : 0≤μ j := div_nonneg (Nat.cast_nonneg _) cp.le
    exact raw.trans (mul_le_mul_of_nonneg_right ((add_le_add_right upper 1).trans cost)
      (mul_nonneg (Nat.cast_nonneg _) nonneg))
  have supported : (∑ j,μ j)=M.supportMean T := by
    dsimp only [μ,supportMean,C];rw [←sum_div,M.supported_count,Nat.cast_sum]
  have score (w : M.Word) : (∑ j,f j (w j))=((M.blocks w∩T).card:ℝ) := by
    dsimp only [f]
    simp_rw [←M.local_score]
    rw [←Nat.cast_sum];exact congrArg Nat.cast (M.whole_score T w)
  have qualified (j : M.master) : s*μ j≤u :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (capacity j) cp.le) ss).trans limit
  have b := centered_product_tail f μ ss hu qualified (fun _ _ => Nat.cast_nonneg _) mean var W
    (fun w hw => (score w).trans_le ((small w hw).trans_eq (by rw [supported])))
  simpa only [supported] using b

#print axioms centered_supported_tail
end
end Erdos722.BlockRefinements.Model
