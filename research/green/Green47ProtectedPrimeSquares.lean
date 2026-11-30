import Mathlib

/-! A single new prime square can have a prescribed nonzero value modulo
one prime, while retaining value one on every other protected prime. -/

namespace Green47ProtectedPrimeSquares

open Finset

theorem choose_prime {p L : ℕ} (pp : p.Prime) (hL : 0 < L) (away : ¬p∣L)
    (F : Finset ℕ) (primes : ∀ q∈F, q.Prime) (a : ℕ) (ha : a.Coprime p) (N : ℕ) :
    ∃ q > N, q.Prime ∧ q ≡ a [MOD p] ∧ q ≡ 1 [MOD L] ∧
      ∀ s∈F, s≠p → q ≡ 1 [MOD s] := by
  classical
  let K := L*∏ s ∈ F.erase p, s
  have hK : 0 < K := Nat.mul_pos hL (prod_pos fun s hs => (primes s (mem_of_mem_erase hs)).pos)
  have co : p.Coprime K := (pp.coprime_iff_not_dvd.mpr away).mul_right
    (Nat.Coprime.prod_right fun s hs => (Nat.coprime_primes pp (primes s (mem_of_mem_erase hs))).mpr
      (Ne.symm (ne_of_mem_erase hs)))
  let x := Nat.chineseRemainder co a 1
  have r₁ : (x:ℕ).Coprime p := x.property.1.gcd_eq.trans ha
  have r₂ : (x:ℕ).Coprime K := x.property.2.gcd_eq.trans (by simp)
  obtain ⟨q,hq,prime,cls⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.mul_ne_zero pp.ne_zero hK.ne') (r₁.mul_right r₂)
  have k : q ≡ 1 [MOD K] := (cls.of_dvd (dvd_mul_left K p)).trans x.property.2
  refine ⟨q,hq,prime,(cls.of_dvd (dvd_mul_right p K)).trans x.property.1,
    k.of_dvd (dvd_mul_right L _),?_⟩
  intro s hs other
  exact k.of_dvd ((dvd_prod_of_mem (fun s : ℕ => s) (mem_erase.mpr ⟨other,hs⟩)).trans
    (dvd_mul_left _ L))

end Green47ProtectedPrimeSquares

#print axioms Green47ProtectedPrimeSquares.choose_prime
