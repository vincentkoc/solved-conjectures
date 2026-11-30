import Green51DenseThinnedDoubles
import Green51GreedyQuotient

/-! # Nearly full linear images of positive-density doubles -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

def output_bits (n : ℕ) := n-(Nat.log 2 n+5)

theorem full_image {n : ℕ} (D : Finset (Cube n)) (mass : 2^n≤16*D.card) :
    ∃ P : Cube n →ₗ[F] Cube (output_bits n), D.image P=univ := by
  let d := output_bits n
  have fit : d≤n := Nat.sub_le ..
  have pos := Nat.two_pow_pos n
  have non : D.Nonempty := card_pos.mp (by omega)
  apply Green51QuotientCover.quotient_of_count D fit non
  by_cases h : n≤Nat.log 2 n+5
  · have z : d=0 := Nat.sub_eq_zero_of_le h
    change d*2^d≤_
    simp [z]
  · have total : d+(Nat.log 2 n+5)=n := Nat.sub_add_cancel (by omega)
    have bits := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have scale : 16*d≤2^(Nat.log 2 n+5) := by
      rw [pow_add]
      rw [pow_succ] at bits
      norm_num
      omega
    have budget : 16*(d*2^d)≤2^n := calc
      _ = 2^d*(16*d) := by ring
      _ ≤ 2^d*2^(Nat.log 2 n+5) := Nat.mul_le_mul_left _ scale
      _ = _ := by rw [←pow_add,total]
    exact Nat.le_of_mul_le_mul_left (budget.trans mass) (by decide : 0<16)

end Green51SidonThinning

#print axioms Green51SidonThinning.output_bits
#print axioms Green51SidonThinning.full_image
