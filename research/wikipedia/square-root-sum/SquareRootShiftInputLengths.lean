import SquareRootShiftGeneratorCount

/-! Bit lengths of the CRT examples in the pinned encoding. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open BitstringEncoding Computability RadicalSeparation

private theorem positive_bits (p : PosNum) : 2^(encodePosNum p).length ≤ 2*(p:ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    simp only [encodePosNum,List.length_cons,pow_succ,PosNum.cast_bit0]
    omega
  | bit1 p ih =>
    simp only [encodePosNum,List.length_cons,pow_succ,PosNum.cast_bit1]
    omega

theorem input_width {v E : ℕ} (h : v<2^E) : (bitEncode v).length ≤ E := by
  have aux (z : Num) : 2^(encodeNum z).length ≤ 2*(z:ℕ)+1 := by
    cases z with
    | zero => decide
    | pos p => exact (positive_bits p).trans (Nat.le_succ _)
  have hn := aux (v:Num)
  rw [Num.to_of_nat] at hn
  change 2^(bitEncode v).length ≤ 2*v+1 at hn
  by_contra! hh
  have bad := Nat.pow_le_pow_right (by decide : 0<2) (show E+1≤(bitEncode v).length by omega)
  rw [pow_succ] at bad
  omega

private theorem list_width (a : List ℕ) {E : ℕ} (h : ∀ x ∈ a, x<2^E) :
    (bitEncode a).length ≤ a.length*(2*E+1) := by
  induction a with
  | nil => change 0 ≤ 0*(2*E+1); simp
  | cons x l ih =>
    have e := input_width (h x (List.mem_cons_self ..))
    have t := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [cons_width,List.length_cons,Nat.succ_mul l.length]
    omega

theorem pair_width_upper (A B : List ℕ) {E : ℕ} (h : ∀ x ∈ A++B, x<2^E) :
    inputBits A B ≤ 2*(A.length+B.length)*(2*E+1)+1 := by
  have ha := list_width A (fun x hx => h x (List.mem_append_left _ hx))
  have hb := list_width B (fun x hx => h x (List.mem_append_right _ hx))
  rw [pair_width]
  nlinarith only [ha,hb,Nat.zero_le (B.length*(2*E+1))]

private theorem prefactor (n : ℕ) : 2*n*(n+1)^n+2 ≤ 2^((n+2)^2) := by
  have a : n+1 ≤ 2^(n+1) := (Nat.lt_two_pow_self).le
  have b : 2*n ≤ 2^(n+1) := by rw [pow_succ]; have := (show n<2^n from Nat.lt_two_pow_self); omega
  have h := Nat.mul_le_mul b (Nat.pow_le_pow_left a n)
  rw [←pow_mul,←pow_add] at h
  have e : ((n+1)+(n+1)*n)+2 ≤ (n+2)^2 := by nlinarith
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) e)
  rw [pow_add]
  have pos := Nat.two_pow_pos ((n+1)+(n+1)*n)
  omega

theorem bounded_labels (n : ℕ) (hn : 0<n) :
    ∃ (T : ℕ) (p : Fin n → ℕ), 0<T ∧ 2*n*(n+1)^n ≤ T ∧
      T+n < 2^(8*(n+2)^2) ∧
      ∀ i, (p i).Prime ∧ p i ∣ T+i.val ∧ ¬(p i)^2 ∣ T+i.val ∧
        ∀ j : Fin n, p i ∣ T+j.val → j=i := by
  let K := 2*n*(n+1)^n
  obtain ⟨T,p,lo,hi,labels⟩ := labelled_translate n K
  have hp : 0<K := by dsimp [K]; positivity
  have up : T < 2^((n+2)^2+4*n^2) := by
    rw [pow_add]
    exact hi.trans_le (Nat.mul_le_mul_right _ (prefactor n))
  have en : n ≤ (n+2)^2+4*n^2 := by nlinarith
  have low : n < 2^((n+2)^2+4*n^2) := (show n<2^n from Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) en)
  refine ⟨T,p,hp.trans_le lo,lo,?_,labels⟩
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show ((n+2)^2+4*n^2)+1 ≤ 8*(n+2)^2 by nlinarith))
  rw [pow_succ]
  omega

#print axioms PolyTime.RadicalShift.input_width
#print axioms PolyTime.RadicalShift.bounded_labels

end PolyTime.RadicalShift
