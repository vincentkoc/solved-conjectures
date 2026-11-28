import Erdos722HyperplaneBlockProfile

/-! # A small flat leaves at least five eighths of the blocks with at most one zero -/
namespace Erdos722.BinaryFlats
open Finset FourPoint QuadSwitch AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem triple_block_number (d : ℕ) :
    let n := 2^d
    24*blockNumber n=n*(n-1)*(n-2) := by
  let Q := cubeRule d
  have flag := sqs_flags Q.isBlockDesign ∅ (by simp)
  have quad : 4*Q.blocks.card=(2^d).choose 3 := by
    simpa [Cube,show Nat.choose 4 3=4 by decide] using flag
  have size : Q.blocks.card=blockNumber (2^d) := by
    rw [base_block_count Q.isBlockDesign]
    simp [blockNumber,Cube]
  rw [size] at quad
  have triple := Nat.descFactorial_eq_factorial_mul_choose (2^d) 3
  norm_num [Nat.descFactorial,Nat.factorial] at triple
  rw [←quad] at triple
  dsimp only
  nlinarith only [triple]

theorem profile_total {d : ℕ} {C : Finset (Cube d)} (law : Closed C) :
    let n := 2^d
    let m := C.card
    noneInside n m+oneInside n m+twoInside n m+fourInside m=blockNumber n := by
  have tot := total_intersections (cubeRule d).isBlockDesign C
  obtain ⟨a4,a3,a2,a1,a0⟩ := intersection_numbers law
  simp only [a4,a3,a2,a1,a0,add_zero,base_block_count (cubeRule d).isBlockDesign,
    Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] at tot
  exact tot

theorem small_flat_pairs {d : ℕ} {C : Finset (Cube d)} (law : Closed C) (small : 4*C.card≤2^d) :
    8*(twoInside (2^d) C.card+fourInside C.card)≤3*blockNumber (2^d) := by
  let n := 2^d
  let m := C.card
  let K := twoInside n m+6*fourInside m
  have moment := flag_moment (cubeRule d).isBlockDesign C (k:=2) (by decide)
  rw [grouped_moment (cubeRule d).isBlockDesign] at moment
  obtain ⟨a4,a3,a2,a1,a0⟩ := intersection_numbers law
  norm_num [sum_range_succ,a0,a1,a2,a3,a4,Cube] at moment
  have pairs : 2*K=m.choose 2*(n-2) := by
    dsimp [K]
    change 2*(twoInside n m+fourInside m*Nat.choose 4 2)=m.choose 2*(n-2) at moment
    rw [show Nat.choose 4 2=6 by decide,Nat.mul_comm (fourInside m) 6] at moment
    exact moment
  have mc := Nat.descFactorial_eq_factorial_mul_choose m 2
  norm_num [Nat.descFactorial,Nat.factorial] at mc
  have four : 4*K=m*(m-1)*(n-2) := calc
    _=2*(2*K) := by ring
    _=_ := by rw [pairs,←mul_assoc,←mc];ring
  have compare : 16*m*(m-1)≤n*(n-1) := calc
    _=(4*m)*(4*(m-1)) := by ring
    _≤_ := Nat.mul_le_mul small (by change 4*m≤n at small;omega)
  have scaled := Nat.mul_le_mul_right (n-2) compare
  have total : 24*blockNumber n=n*(n-1)*(n-2) := triple_block_number d
  change 8*(twoInside n m+fourInside m)≤_
  dsimp [K] at four
  nlinarith only [scaled,total,four,Nat.zero_le (fourInside m)]

theorem hyperplane_blocks_lower {q : ℕ} (large : 2≤q) :
    blockNumber (2^(q+1))≤16*fourInside (2^q) := by
  let m := 2^q
  have eq : 2^(q+1)=2*m := by dsimp [m];ring
  have T := triple_block_number (q+1)
  have H := triple_block_number q
  change 24*blockNumber (2^(q+1))=2^(q+1)*(2^(q+1)-1)*(2^(q+1)-2) at T
  rw [eq] at T ⊢
  change 24*fourInside m=m*(m-1)*(m-2) at H
  have size : 4≤m := (show 2^2≤2^q from Nat.pow_le_pow_right (by decide : 0<2) large)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le size
  change m=4+j at hj
  have a : m-1=3+j := by omega
  have b : m-2=2+j := by omega
  have c : 2*m-1=7+2*j := by omega
  have e : 2*m-2=6+2*j := by omega
  rw [a,b] at H
  rw [c,e] at T
  rw [hj] at H T
  change blockNumber (2*m)≤16*fourInside m
  rw [hj]
  nlinarith only [H,T,Nat.zero_le j,Nat.zero_le (j*j),Nat.zero_le (j*j*j)]

#print axioms triple_block_number
#print axioms profile_total
#print axioms small_flat_pairs
#print axioms hyperplane_blocks_lower
end
end Erdos722.BinaryFlats
