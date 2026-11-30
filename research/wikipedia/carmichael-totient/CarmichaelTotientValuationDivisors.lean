import CarmichaelTotientLocalCounts

/-! # Divisibility of the totient from prime factors in fixed progressions -/

open Finset
namespace CarmichaelTotient.LocalMultiplicities

def hits (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter (· ∣ n)

theorem hit_power_dvd {p n : ℕ} (np : n ≠ 0) (S : Finset ℕ)
    (pr : ∀ q ∈ S, q.Prime) (cl : ∀ q ∈ S, p ∣ q-1) :
    p^(hits S n).card ∣ n.totient := by
  have sub : hits S n ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨hs,dv⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨pr q hs,dv,np⟩
  have pow := Finset.prod_dvd_prod_of_dvd (s:=hits S n) (fun _ ↦ p) (fun q ↦ q-1)
    (fun q hq ↦ cl q (mem_filter.mp hq).1)
  rw [Finset.prod_const] at pow
  rw [Nat.totient_eq_div_primeFactors_mul n]
  exact (pow.trans (prod_dvd_prod_of_subset _ _ _ sub)).trans (dvd_mul_left ..)

theorem combined_dvd {T : Finset ℕ} {v : ℕ → ℕ} {t : ℕ}
    (pr : ∀ p ∈ T, p.Prime) (powers : ∀ p ∈ T, p^(v p) ∣ t) :
    (∏ p ∈ T, p^(v p)) ∣ t := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have inc : T ⊆ insert p T := subset_insert _ _
    rw [prod_insert hp]
    have cp : (p^(v p)).Coprime (∏ q ∈ T, q^(v q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have ne : p ≠ q := fun h ↦ hp (h ▸ hq)
      exact (((Nat.coprime_primes (pr p (mem_insert_self ..)) (pr q (inc hq))).mpr ne).pow _ _)
    exact cp.mul_dvd_of_dvd_of_dvd (powers p (mem_insert_self ..))
      (ih (fun q hq ↦ pr q (inc hq)) (fun q hq ↦ powers q (inc hq)))

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.hit_power_dvd
#print axioms CarmichaelTotient.LocalMultiplicities.combined_dvd
