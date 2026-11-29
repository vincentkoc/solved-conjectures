import CunninghamPairedDivisorLevels

/-! Recover the valuation of a paired prefix product from its prime-power hit counts. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

theorem site_positive {x : ℕ} (xp : 0 < x) (i : ℕ) :
    0 < firstKindTerm x i ∧ 0 < secondKindTerm x i := by
  induction i with
  | zero => exact ⟨xp,xp⟩
  | succ i ih => simp only [firstKindTerm,secondKindTerm];omega

theorem prefix_succ (k x : ℕ) : prefixProduct (k+1) x =
    prefixProduct k x * (firstKindTerm x k * secondKindTerm x k) := by
  simp only [prefixProduct,prod_range_succ]

theorem prefix_pos (k : ℕ) {x : ℕ} (xp : 0 < x) : 0 < prefixProduct k x :=
  prod_pos (fun i _ => Nat.mul_pos (site_positive xp i).1 (site_positive xp i).2)

theorem levels_succ (m k x : ℕ) : levelHits m (k+1) x =
    levelHits m k x + (if m∣firstKindTerm x k then 1 else 0) +
      (if m∣secondKindTerm x k then 1 else 0) := by
  by_cases a : m∣firstKindTerm x k <;> by_cases b : m∣secondKindTerm x k <;>
    simp [levelHits,range_add_one,filter_insert,a,b] <;> omega

theorem prefix_valuation {q B x : ℕ} (prime : q.Prime) (xp : 0 < x) (k : ℕ)
    (cap : prefixProduct k x < q^B) : (prefixProduct k x).factorization q =
      ∑ e∈Ico 1 B,levelHits (q^e) k x := by
  induction k with
  | zero => simp [prefixProduct,levelHits]
  | succ k ih =>
    obtain ⟨ap,bp⟩ := site_positive xp k
    have pp := prefix_pos k xp
    rw [prefix_succ] at cap ⊢
    have big : firstKindTerm x k * secondKindTerm x k ≤
        prefixProduct k x*(firstKindTerm x k*secondKindTerm x k) := Nat.le_mul_of_pos_left _ pp
    have prev := (Nat.le_mul_of_pos_right (prefixProduct k x) (Nat.mul_pos ap bp)).trans_lt cap
    have a := (Nat.le_mul_of_pos_right _ bp).trans_lt (big.trans_lt cap)
    have b := (Nat.le_mul_of_pos_left _ ap).trans_lt (big.trans_lt cap)
    simp only [levels_succ,sum_add_distrib,sum_boole,Nat.factorization_mul pp.ne' (Nat.mul_pos ap bp).ne',
      Nat.factorization_mul ap.ne' bp.ne',Finsupp.add_apply,ih prev,
      Nat.factorization_eq_card_pow_dvd_of_lt prime ap a,Nat.factorization_eq_card_pow_dvd_of_lt prime bp b]
    simp only [Nat.cast_id] at *
    omega

theorem valuation_le_of_levels {q x y k : ℕ} (prime : q.Prime) (xp : 0 < x) (yp : 0 < y)
    (h : ∀ e>0,levelHits (q^e) k x≤levelHits (q^e) k y) :
    (prefixProduct k x).factorization q≤(prefixProduct k y).factorization q := by
  let B := max (prefixProduct k x) (prefixProduct k y)
  have bound : B<q^B := (Nat.lt_two_pow_self (n:=B)).trans_le (Nat.pow_le_pow_left prime.two_le _)
  rw [prefix_valuation prime xp k ((le_max_left ..).trans_lt bound),
    prefix_valuation prime yp k ((le_max_right ..).trans_lt bound)]
  exact sum_le_sum (fun e he => h e (mem_Ico.mp he).1)

#print axioms prefix_valuation
#print axioms valuation_le_of_levels
end CunninghamChain.PairedFixedDivisor
