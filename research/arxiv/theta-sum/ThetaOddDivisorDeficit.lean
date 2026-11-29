import ThetaDivisibleDiagonal

/-! An explicit reciprocal-square measure of the odd conductors omitted by one period. -/
namespace Arxiv.«2501.03234».ThetaOddDivisorDeficit
open Finset Filter Real
noncomputable section

def w (n : ℕ) : ℝ := ((n:ℝ)^2)⁻¹
def gap (m : ℕ) : ℝ := π^2/8-∑ d∈m.divisors.filter Odd,w d
def miss (m n : ℕ) : ℝ := if Odd n ∧ ¬n∣m then w n else 0

theorem nonneg (m n : ℕ) : 0≤ miss m n := by unfold miss w;split_ifs <;> positivity

theorem hasSum (m : ℕ) [NeZero m] : HasSum (miss m) (gap m) := by
  let a := fun n : ℕ => if Odd n then w n else 0
  have he : HasSum (fun n : ℕ => a (2*n)) 0 := by
    apply (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0).congr_fun
    intro n;simp [a,Nat.odd_iff]
  have ho : HasSum (fun n : ℕ => a (2*n+1)) (π^2/8) := by
    apply ThetaDivisibleDiagonal.odd_reciprocal_square.congr_fun
    intro n;simp [a,w,Nat.odd_iff]
  have ha : HasSum a (π^2/8) := by simpa only [zero_add] using he.even_add_odd ho
  let D := m.divisors.filter Odd
  have hf : HasSum (fun n : ℕ => if n∈D then w n else 0) (∑ n∈D,w n) := by
    have H : HasSum (fun n : ℕ => if n∈D then w n else 0) (∑ n∈D,if n∈D then w n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
    simpa using H
  apply (ha.sub hf).congr_fun
  intro n
  by_cases ho : Odd n <;> by_cases hd : n∣m <;> simp [a,D,miss,ho,hd,NeZero.ne m]

theorem finite_le {m : ℕ} [NeZero m] (s : Finset ℕ) (h : ∀ n∈s,Odd n ∧ ¬n∣m) :
    ∑ n∈s,w n≤gap m := by
  have H := hasSum m
  rw [←H.tsum_eq]
  exact (sum_congr rfl (fun n hn => (if_pos (h n hn) : miss m n=w n).symm)).le.trans
    (H.summable.sum_le_tsum s (fun n _ => nonneg m n))

#print axioms hasSum
#print axioms finite_le
end
end Arxiv.«2501.03234».ThetaOddDivisorDeficit
