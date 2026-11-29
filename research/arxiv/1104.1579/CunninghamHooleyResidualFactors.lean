import CunninghamSeriesIndexTightness

/-! A large residual index has a large prime divisor or a high power
of a small prime; only the latter costs a fixed progression modulus. -/
namespace CunninghamChain.SeriesDeficit
open Finset
open scoped Classical

theorem large_index_alternative {n Y e : ℕ} (nz : n≠0) (large : Y.factorial^e<n) :
    (∃ q : ℕ, q.Prime ∧ Y<q ∧ q∣n) ∨
    ∃ q : ℕ, q.Prime ∧ q≤Y ∧ q^(e+1)∣n := by
  by_contra! h
  have bounded : n∣Y.factorial^e := by
    apply (Nat.factorization_le_iff_dvd nz (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
    intro q
    by_cases pos : 0<n.factorization q
    · have pr : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr pos.ne')
      have dv := Nat.dvd_of_factorization_pos pos.ne'
      have small : q≤Y := le_of_not_gt (fun big => h.1 q pr big dv)
      have v : n.factorization q≤e := le_of_not_gt (fun big =>
        h.2 q pr small ((pr.pow_dvd_iff_le_factorization nz).mpr big))
      have fact := pr.factorization_pos_of_dvd (Nat.factorial_ne_zero Y) (Nat.dvd_factorial pr.pos small)
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact v.trans (Nat.le_mul_of_pos_right _ fact)
    · exact (Nat.eq_zero_of_not_pos pos) ▸ Nat.zero_le _
  exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) bounded)) large

noncomputable def residual (p : ℕ) := (p-1)/orderOf (2:ZMod p)

theorem order_mul_residual {p : ℕ} (pp : p.Prime) (odd : 2<p) :
    orderOf (2:ZMod p)*residual p=p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide) odd) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  exact Nat.mul_div_cancel' dv

theorem large_residual_cases {p Y e : ℕ} (pr : p.Prime) (odd : 2<p)
    (large : Y.factorial^e*orderOf (2:ZMod p)<p-1) :
    (∃ q : ℕ, q.Prime ∧ Y<q ∧ q∣residual p) ∨
    ∃ q : ℕ, q.Prime ∧ q≤Y ∧ q^(e+1)∣p-1 := by
  have eq := order_mul_residual pr odd
  have nz : residual p≠0 := by intro h;rw [h,mul_zero] at eq;omega
  have hi : Y.factorial^e<residual p := by
    rw [←eq,mul_comm (Y.factorial^e)] at large
    exact Nat.lt_of_mul_lt_mul_left large
  rcases large_index_alternative nz hi with h|⟨q,qp,qs,dv⟩
  · exact Or.inl h
  · exact Or.inr ⟨q,qp,qs,dv.trans (eq ▸ dvd_mul_left ..)⟩

#print axioms large_index_alternative
#print axioms large_residual_cases
end CunninghamChain.SeriesDeficit
