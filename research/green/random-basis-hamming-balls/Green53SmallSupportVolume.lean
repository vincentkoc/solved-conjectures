import Green53BasisRelationSieve

/-! # Generating-function bounds for the number of short coordinate supports -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

theorem tilted_support_count (K n D L : ℕ) (pos : 0<L) :
    (short_supports K n D).card * L^(K*n) ≤ L^D*(L+1)^(K*n) := by
  classical
  let I := Fin K × Fin n
  let S := short_supports K n D
  have all : ∑ T : Finset I, L^(K*n-T.card) = (L+1)^(K*n) := by
    have eqn := Fintype.prod_add (fun _ : I => 1) (fun _ : I => L)
    simpa [I,card_compl,Nat.add_comm] using eqn.symm
  have per (T : Finset I) (h : T∈S) : L^(K*n) ≤ L^D*L^(K*n-T.card) := by
    rw [←pow_add]
    have size := (mem_filter.mp h).2.2
    apply Nat.pow_le_pow_right pos
    omega
  calc
    _ = ∑ _T ∈ S, L^(K*n) := by simp [S]
    _ ≤ ∑ T ∈ S, L^D*L^(K*n-T.card) := sum_le_sum per
    _ ≤ ∑ T : Finset I, L^D*L^(K*n-T.card) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
    _ = _ := by rw [←mul_sum,all]

theorem denominator_block (K L : ℕ) (pos : 0<L) (large : 4*K≤L) :
    (L+1)^(2*K) ≤ 2*L^(2*K) := by
  have aux (i : ℕ) (hi : i ≤ L) : (L-i)*(L+1)^i ≤ L*L^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (L-(i+1))*(L+1) ≤ (L-i)*L := by
        have off : L-i=(L-(i+1))+1 := by omega
        rw [off]
        nlinarith [Nat.sub_le L (i+1)]
      have a := Nat.mul_le_mul_right ((L+1)^i) step
      have b := Nat.mul_le_mul_right L (ih (by omega))
      rw [pow_succ,pow_succ]
      nlinarith
  have z := aux (2*K) (by omega)
  have dz := Nat.mul_le_mul_right ((L+1)^(2*K)) (show L ≤ 2*(L-2*K) by omega)
  apply Nat.le_of_mul_le_mul_left (c:=L) _ pos
  nlinarith

end Green53BasisHoles

#print axioms Green53BasisHoles.tilted_support_count
#print axioms Green53BasisHoles.denominator_block
