import CunninghamJonesIntegralRootCoefficients

/-! The truncated integral series squares correctly through the middle coefficient. -/
namespace CunninghamChain.JonesEffectiveSquareGaps
open Polynomial Finset
noncomputable section

def seriesPart (a : ℕ → ℤ) (m : ℕ) := PowerSeries.trunc m (PowerSeries.mk (correction a))
def reciprocalRoot (a : ℕ → ℤ) (m : ℕ) : ℤ[X] := 1+C 2*seriesPart a m*X

theorem part_coeff (a : ℕ → ℤ) {m i : ℕ} (lt : i < m) :
    (seriesPart a m).coeff i=correction a i := by
  simp [seriesPart,PowerSeries.coeff_trunc,lt,PowerSeries.coeff_mk]

theorem reciprocal_coeff (a : ℕ → ℤ) (m : ℕ) :
    (reciprocalRoot a m).coeff 0=1 ∧
    ∀ i < m, (reciprocalRoot a m).coeff (i+1)=2*correction a i := by
  constructor
  · simp [reciprocalRoot]
  · intro i lt
    simp [reciprocalRoot,coeff_mul_X,coeff_one,part_coeff a lt]

theorem reciprocal_degree (a : ℕ → ℤ) {m : ℕ} (pos : 0 < m) : (reciprocalRoot a m).natDegree ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have bound := PowerSeries.natDegree_trunc_lt (PowerSeries.mk (correction a)) k
  apply (natDegree_add_le ..).trans
  apply max_le (by simp)
  apply (natDegree_mul_le ..).trans
  have lit := natDegree_C_mul_le (2:ℤ) (seriesPart a (k+1))
  change (seriesPart a (k+1)).natDegree<k+1 at bound
  simp only [natDegree_X]
  change (C 2*seriesPart a (k+1)).natDegree+1≤k+1
  omega

theorem part_convolution (a : ℕ → ℤ) {m n : ℕ} (low : n < m) :
    ((seriesPart a m)^2).coeff n =
      ∑ j : Fin (n+1),correction a j.val * correction a (n-j.val) := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have lo : j.val < m := by have := j.isLt;omega
  rw [part_coeff a lo,part_coeff a (show n-j.val < m by omega)]

theorem reciprocal_matches (a : ℕ → ℤ) {m : ℕ} (i : ℕ) (low : i < m) :
    ((reciprocalRoot a m)^2).coeff (i+1)=4*a i := by
  let b := seriesPart a m
  have pol : (reciprocalRoot a m)^2=1+C 4*b*X+C 4*b^2*X*X := by
    dsimp [reciprocalRoot,b]
    simp only [Polynomial.C_ofNat]
    ring
  rw [pol]
  simp only [coeff_add,coeff_one,Nat.succ_ne_zero,if_false,zero_add,coeff_mul_X,coeff_C_mul]
  change 4*(seriesPart a m).coeff i+(C 4*(seriesPart a m)^2*X).coeff i=_
  rw [part_coeff a low]
  cases i with
  | zero => rw [correction.eq_1 a 0];simp
  | succ n =>
    rw [coeff_mul_X,coeff_C_mul,part_convolution a (show n < m by omega),correction.eq_1 a (n+1)]
    simp only [Nat.add_sub_cancel]
    ring

#print axioms part_convolution
#print axioms reciprocal_matches
end
end CunninghamChain.JonesEffectiveSquareGaps
