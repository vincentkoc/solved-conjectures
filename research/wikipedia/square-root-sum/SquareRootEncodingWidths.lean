import SquareRootGeneratorGap

/-! The pinned list and pair encoding bounds both the sum of all radicands and
the product of any positive generators chosen from the input. -/
namespace PolyTime.RadicalSeparation
open BitstringEncoding Computability

def inputBits (a b : List ℕ) : ℕ := (bitEncode (a,b)).length

theorem positive_width (p : PosNum) : (p:ℕ) < 2^(encodePosNum p).length := by
  induction p with
  | one => decide
  | bit1 p ih => simp only [encodePosNum,List.length_cons,pow_succ,PosNum.cast_bit1]; omega
  | bit0 p ih => simp only [encodePosNum,List.length_cons,pow_succ,PosNum.cast_bit0]; omega

theorem natural_width (n : ℕ) : n+1 ≤ 2^(bitEncode n).length := by
  have num (v : Num) : (v:ℕ) < 2^(encodeNum v).length := by
    cases v with
    | zero => decide
    | pos p => exact positive_width p
  have h := num (n:Num)
  rw [Num.to_of_nat] at h
  exact h

theorem cons_width (n : ℕ) (l : List ℕ) :
    (bitEncode (n::l)).length = 2*(bitEncode n).length+1+(bitEncode l).length := by
  change ((delimit (bitEncode n)) ++ bitEncode l).length = _
  rw [List.length_append,length_delimit]

theorem pair_width (a b : List ℕ) :
    inputBits a b = 2*(bitEncode a).length+1+(bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append,length_delimit]

theorem sum_width (l : List ℕ) : 1+l.sum ≤ 2^(bitEncode l).length := by
  induction l with
  | nil => decide
  | cons n l ih =>
    rw [List.sum_cons,cons_width]
    calc
      _ ≤ (n+1)*(1+l.sum) := by nlinarith [Nat.zero_le (n*l.sum)]
      _ ≤ 2^(bitEncode n).length * 2^(bitEncode l).length := Nat.mul_le_mul (natural_width n) ih
      _ ≤ _ := by rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega

theorem mass_width (a b : List ℕ) : 1+a.sum+b.sum ≤ 2^inputBits a b := by
  calc
    _ ≤ (1+a.sum)*(1+b.sum) := by nlinarith [Nat.zero_le (a.sum*b.sum)]
    _ ≤ 2^(bitEncode a).length * 2^(bitEncode b).length := Nat.mul_le_mul (sum_width a) (sum_width b)
    _ ≤ _ := by rw [←pow_add,pair_width];apply Nat.pow_le_pow_right (by decide);omega

theorem sublist_prod_width {ds l : List ℕ} (h : ds.Sublist l) :
    ds.prod ≤ 2^(bitEncode l).length := by
  induction h with
  | slnil => decide
  | cons n h ih =>
    rw [cons_width]
    exact ih.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | cons_cons n h ih =>
    rw [List.prod_cons,cons_width]
    calc
      _ ≤ 2^(bitEncode n).length * 2^(bitEncode _).length :=
        Nat.mul_le_mul (Nat.le_of_succ_le (natural_width n)) ih
      _ ≤ _ := by rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega

theorem list_append_width (a b : List ℕ) :
    (bitEncode (a++b)).length = (bitEncode a).length + (bitEncode b).length := by
  induction a with
  | nil => change (bitEncode b).length = 0+(bitEncode b).length; omega
  | cons n l ih => simp only [List.cons_append,cons_width,ih]; omega

theorem generators_width {ds a b : List ℕ} (h : ds.Sublist (a++b)) :
    ds.prod ≤ 2^inputBits a b := by
  apply (sublist_prod_width h).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [list_append_width,pair_width]
  omega

theorem rootSum_le_sum (l : List ℕ) : rootSum l ≤ (l.sum:ℝ) := by
  induction l with
  | nil => simp [rootSum]
  | cons n l ih =>
    have hs : Real.sqrt (n:ℝ) ≤ n := by
      cases n with
      | zero => simp
      | succ n =>
        apply (Real.sqrt_le_iff).mpr
        constructor
        · positivity
        · push_cast
          nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
    change Real.sqrt n + rootSum l ≤ ((n+l.sum:ℕ):ℝ)
    rw [Nat.cast_add]
    exact add_le_add hs ih

#print axioms PolyTime.RadicalSeparation.positive_width
#print axioms PolyTime.RadicalSeparation.natural_width
#print axioms PolyTime.RadicalSeparation.cons_width
#print axioms PolyTime.RadicalSeparation.pair_width
#print axioms PolyTime.RadicalSeparation.sum_width
#print axioms PolyTime.RadicalSeparation.mass_width
#print axioms PolyTime.RadicalSeparation.sublist_prod_width
#print axioms PolyTime.RadicalSeparation.list_append_width
#print axioms PolyTime.RadicalSeparation.generators_width
#print axioms PolyTime.RadicalSeparation.rootSum_le_sum
end PolyTime.RadicalSeparation
