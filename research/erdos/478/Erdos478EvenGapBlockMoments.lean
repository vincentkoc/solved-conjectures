import Erdos478EvenGapWeightedRoots

/-! Distinct blocks have zero centered covariance. The centered second moment
inside one block has a majorant of limiting mean at most 24. -/
namespace Erdos478.EvenGapBlocks
open Finset Filter Topology RootMoments
open GapVariance (weight mass)
noncomputable section

def sample (i : ℕ) : ℕ → ℝ := ∑ r∈block i, obs r
def size (i : ℕ) := mass (block i)
def deviation (i : ℕ) : ℕ → ℝ := sample i - size i • 1

theorem sample_mean (A : PrimeAverage) (i : ℕ) :
    Tendsto (fun X => A.avg X (sample i)) atTop (𝓝 (size i)) := by
  simp only [sample,map_sum,size,GapVariance.mass]
  exact tendsto_finsetSum _ fun r _ => obs_mean A r

private theorem ordered_mean (A : PrimeAverage) {i j : ℕ} (ij : i<j) :
    Tendsto (fun X => A.avg X (sample i * sample j)) atTop (𝓝 (size i * size j)) := by
  simp only [sample,size,GapVariance.mass,sum_mul_sum,map_sum]
  exact tendsto_finsetSum _ fun r hr => tendsto_finsetSum _ fun s hs => obs_mixed_mean A ij hr hs

theorem covariance (A : PrimeAverage) {i j : ℕ} (ij : i≠j) :
    Tendsto (fun X => A.avg X (deviation i * deviation j)) atTop (𝓝 0) := by
  have joint : Tendsto (fun X => A.avg X (sample i * sample j)) atTop (𝓝 (size i*size j)) := by
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact ordered_mean A lt
    · simpa only [mul_comm] using ordered_mean A gt
  have rep : deviation i * deviation j = sample i * sample j - size i • sample j -
      size j • sample i + (size i*size j) • 1 := by
    ext p
    simp only [deviation,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,mul_one,
      smul_eq_mul,Pi.add_apply]
    ring
  simp only [rep,map_add,map_sub,map_smul,smul_eq_mul]
  convert! ((joint.sub ((sample_mean A j).const_mul (size i))).sub
    ((sample_mean A i).const_mul (size j))).add ((constant_mean A).const_mul (size i*size j)) using 2
  ring

def blockUpper (i : ℕ) : ℕ → ℝ := (∑ r∈block i, ∑ s∈block i, upper r s) + (size i)^2 • 1
def blockLimit (i : ℕ) : ℝ := (∑ r∈block i, ∑ s∈block i, upperMass r s) + (size i)^2

theorem block_square (i p : ℕ) (prime : p.Prime) : (deviation i p)^2 ≤ blockUpper i p := by
  have pos : 0≤sample i p := by simp only [sample,Finset.sum_apply];exact sum_nonneg fun r _ => obs_nonneg r p
  have mpos : 0≤size i := (by norm_num : (0:ℝ)≤1).trans (block_mass i).1
  have sq : (sample i p)^2 ≤ ∑ r∈block i, ∑ s∈block i, upper r s p := by
    simp only [sample,Finset.sum_apply,pow_two,sum_mul_sum]
    exact sum_le_sum fun r _ => sum_le_sum fun s _ => product_le r s p prime
  simp only [deviation,blockUpper,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    mul_one,Pi.add_apply,Finset.sum_apply]
  nlinarith [mul_nonneg pos mpos]

theorem block_mean (A : PrimeAverage) (i : ℕ) :
    Tendsto (fun X => A.avg X (blockUpper i)) atTop (𝓝 (blockLimit i)) := by
  simp only [blockUpper,blockLimit,map_sum,map_add,map_smul,smul_eq_mul]
  have sums := tendsto_finsetSum (block i) fun r _ => tendsto_finsetSum (block i) fun s _ => upper_mean A r s
  simpa only [mul_one] using sums.add ((constant_mean A).const_mul ((size i)^2))

theorem limit_le (i : ℕ) : blockLimit i ≤ 24 := by
  classical
  have point (r s : Nat.Primes) :
      upperMass r s ≤ (if r=s then 2*weight r else 0) + (4*weight r)*weight s := by
    unfold upperMass
    split_ifs with h
    · linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (weight_bounds r).1.le) (weight_bounds s).1.le]
    · simp
  have row (r : Nat.Primes) (hr : r∈block i) :
      (∑ s∈block i, upperMass r s) ≤ 2*weight r + 4*weight r*size i := by
    calc
      _ ≤ _ := sum_le_sum fun s _ => point r s
      _ = _ := by simp [sum_add_distrib,←mul_sum,size,GapVariance.mass,hr]
  have total : (∑ r∈block i, ∑ s∈block i, upperMass r s) ≤ 2*size i+(4*size i)*size i := by
    calc
      _ ≤ _ := sum_le_sum row
      _ = _ := by simp [sum_add_distrib,←sum_mul,←mul_sum,size,GapVariance.mass]
  have lo : 1≤size i := (block_mass i).1
  have hi : size i≤2 := (block_mass i).2
  unfold blockLimit
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤2+size i by linarith)]

#print axioms covariance
#print axioms block_square
#print axioms limit_le
end
end Erdos478.EvenGapBlocks
