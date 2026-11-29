import Mathlib

/-! Decode natural-number syndrome labels into a binary vector space.
A finite bit mask certifies the set of all nonzero pair sums. -/

namespace Green33BinaryDirections

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def word (n a : ℕ) : Cube n := fun i => if a.testBit i then 1 else 0

theorem word_xor (n a b : ℕ) : word n (a ^^^ b)=word n a+word n b := by
  ext i
  simp only [word,Pi.add_apply,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

@[simp] theorem word_zero (n : ℕ) : word n 0=0 := by ext i;simp [word]

theorem word_bijective (n : ℕ) : Function.Bijective (fun a : Fin (2^n) => word n a.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Cube,Fintype.card_pi,ZMod.card]⟩
  intro a b eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<n
  · have same := congrFun eq (⟨j,hj⟩:Fin n)
    simp only [word] at same
    cases ha : a.val.testBit j <;> cases hb : b.val.testBit j <;> simp_all
  · have big : 2^n≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le big),Nat.testBit_lt_two_pow (b.isLt.trans_le big)]

def bitMask : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| bitMask xs

theorem bitMask_test (L : List ℕ) (x : ℕ) : (bitMask L).testBit x=true ↔ x∈L := by
  induction L with
  | nil => simp [bitMask]
  | cons h t ih =>
    simp only [bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

end Green33BinaryDirections

#print axioms Green33BinaryDirections.word_xor
#print axioms Green33BinaryDirections.word_bijective
#print axioms Green33BinaryDirections.bitMask_test
