import Green53SmallSupportVolume

/-! # Exponential scarcity of short relations in independent random bases -/

open scoped Pointwise

namespace Green53BasisHoles
open scoped Classical

theorem short_support_exponent (K n D s : ℕ) (large : 4*K ≤ 2^s) (sparse : 4*(s*D) ≤ n) :
    (short_supports K n D).card ≤ 2^(n-n/4) := by
  let L := 2^s
  have pos : 0<L := by dsimp [L]; positivity
  let S := (short_supports K n D).card
  have first := tilted_support_count K n D L pos
  have second := denominator_block K L pos large
  have pair : (S*L^(K*n))^2 ≤ (L^D*(L+1)^(K*n))^2 := Nat.pow_le_pow_left first 2
  have block := Nat.pow_le_pow_left second n
  have n2 : K*n*2 = 2*K*n := by ring
  have bnd : ((L+1)^(K*n))^2 ≤ 2^n*(L^(K*n))^2 := by
    rw [←pow_mul,n2,←pow_mul,n2]
    simpa only [mul_pow,←pow_mul] using block
  have sq : S^2 ≤ (L^D)^2 * 2^n := by
    apply Nat.le_of_mul_le_mul_left (c:=(L^(K*n))^2) _ (by positivity)
    rw [mul_pow,mul_pow] at pair
    have z := Nat.mul_le_mul_left ((L^D)^2) bnd
    nlinarith
  have exp_le : S^2 ≤ (2^(n-n/4))^2 := by
    calc
      _ ≤ (L^D)^2 * 2^n := sq
      _ = 2^(s*D*2+n) := by simp only [L,pow_add,pow_mul]
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  change S ≤ _
  by_contra! contra
  exact (Nat.not_lt_of_ge exp_le) (Nat.pow_lt_pow_left contra (by decide))

theorem exponentially_few_bad_bases (K n D s : ℕ) (hn : 4≤n) (large : 4*K ≤ 2^s)
    (sparse : 4*(s*D) ≤ n) :
    (exceptional_frames K n D).card * 2^(n/4-1) ≤ Fintype.card (Fin K → Frame n) := by
  have sieve := basis_sieve K n D
  have vol := short_support_exponent K n D s large sparse
  have product : (short_supports K n D).card * 2^(n/4-1) ≤ 2^n-1 := by
    calc
      _ ≤ 2^(n-n/4)*2^(n/4-1) := Nat.mul_le_mul_right _ vol
      _ = 2^(n-1) := by rw [←pow_add]; congr 1; omega
      _ ≤ _ := by
        have h : 2^n = 2^(n-1)*2 := by rw [←pow_succ,show n-1+1=n by omega]
        have pos : 0 < 2^(n-1) := by positivity
        omega
  have pos : 0<2^n-1 := by
    have h : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply Nat.le_of_mul_le_mul_left (c:=2^n-1) _ pos
  have a := Nat.mul_le_mul_right (2^(n/4-1)) sieve
  have b := Nat.mul_le_mul_right (Fintype.card (Fin K → Frame n)) product
  calc
    _ ≤ (short_supports K n D).card * 2^(n/4-1) * Fintype.card (Fin K → Frame n) := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using a
    _ ≤ _ := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using b

end Green53BasisHoles

#print axioms Green53BasisHoles.short_support_exponent
#print axioms Green53BasisHoles.exponentially_few_bad_bases
