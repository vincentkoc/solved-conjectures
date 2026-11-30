import Green51BirthdayImageBudget
import Green51SparseRateBlocks

/-! # A finite seed of prescribed power-of-two size -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51BirthdayFlatBound
open scoped Classical
local notation "F" => ZMod 2

theorem image_seed {N m k Q : ℕ} (positive : 0<Q) (size : 2*m+density_bits Q k≤N)
    (cut : (2*(Q*N)+1)^2<2^k) :
    ∃ A : Finset (Cube N),A.card=2^m ∧ maxCosetDim F (Cube N) (↑(A+A):Set _)≤k := by
  let M := 2^(m+2)-1
  have slots : M+1=2^(m+2) := Nat.sub_add_cancel (by exact Nat.pos_of_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)))
  have entropy := flat_entropy positive size
  have small : 1+(m+2)*2<N := by
    have extra : 8≤density_bits Q k := (Nat.le_add_left 8 k).trans (Nat.le_add_right _ _)
    omega
  obtain ⟨A,card,flat⟩ := Green50RandomImages.finite_witness M N k (Q*N) 2 (2^m) (by rw [slots,pow_add];norm_num;omega) cut
    (by rw [slots,←pow_mul,show 2*2^((m+2)*2)=2^(1+(m+2)*2) by rw [pow_add,pow_one]]
        exact Nat.pow_lt_pow_right (by decide) small)
    (by rw [slots,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
        convert Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) entropy using 1
        simp only [pow_add,pow_one];ring)
  exact ⟨A,card,Green51ExponentialDensityRate.dimension_of_direction_bound
    (fun W x within => flat W x (by simpa only [two_nsmul] using within))⟩

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.image_seed
