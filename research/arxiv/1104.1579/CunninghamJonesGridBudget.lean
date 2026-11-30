import CunninghamJonesOrderExceptions

/-! The cost of all the order tests at a coefficient is at most proportional
to its bit length. The order-two-generator tests always include the base two. -/
namespace CunninghamChain.JonesOrderGrid
open Finset
open scoped Classical
noncomputable section

def budgets (m R H : ℕ) := m.primeFactors.biUnion fun a =>
  oneFactors a H ∪ twoFactors 2 a R

theorem prime_bit_sum {m L : ℕ} (hm : 0 < m) (hl : m ≤ 2^L) :
    ∑ a∈m.primeFactors, (Nat.log 2 a+1) ≤ 2*L := by
  have lower : 2^(∑ a∈m.primeFactors,Nat.log 2 a) ≤ m := by
    rw [←Finset.prod_pow_eq_pow_sum]
    apply le_trans _ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
    exact prod_le_prod' fun a ha => Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors ha).ne_zero
  have raw : ∑ a∈m.primeFactors, Nat.log 2 a ≤ L :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (lower.trans hl)
  have card : m.primeFactors.card ≤ ∑ a∈m.primeFactors, Nat.log 2 a := by
    calc
      _ = ∑ _a∈m.primeFactors, 1 := by simp
      _ ≤ _ := sum_le_sum fun a ha => Nat.log_pos (by decide) (Nat.prime_of_mem_primeFactors ha).two_le
  calc
    _ = (∑ a∈m.primeFactors, Nat.log 2 a)+m.primeFactors.card := by simp [sum_add_distrib]
    _ ≤ _ := by omega

theorem budgets_card {m L : ℕ} (hm : 0 < m) (hl : m ≤ 2^L) (R H : ℕ) :
    (budgets m R H).card ≤ 2*L*(H^2+4*(R+1)^2*R) := by
  apply (card_biUnion_le ..).trans
  let width := H^2+4*(R+1)^2*R
  calc
    _ ≤ ∑ a∈m.primeFactors, (Nat.log 2 a+1)*width := by
      apply sum_le_sum
      intro a ha
      have sz : a ≤ 2^(Nat.log 2 a+1) := (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (Nat.lt_succ_self _)).le
      have tw : 2 ≤ 2^(Nat.log 2 a+1) := (Nat.prime_of_mem_primeFactors ha).two_le.trans sz
      exact (card_union_le ..).trans ((Nat.add_le_add (one_count a H _ sz) (two_count 2 a R _ tw sz)).trans_eq
        (by dsimp [width];ring))
    _ ≤ _ := by rw [←sum_mul];exact Nat.mul_le_mul_right _ (prime_bit_sum hm hl)

#print axioms prime_bit_sum
#print axioms budgets_card
end
end CunninghamChain.JonesOrderGrid
