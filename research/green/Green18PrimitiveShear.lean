import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! # An integral shear makes the first coordinate a unit modulo the order -/

namespace Green18PrimitiveShear

open Finset

def multiplier (N a : ℕ) := ∏ p ∈ N.primeFactors.filter (fun p => ¬p ∣ a), p

theorem divisors {N p : ℕ} (hp : p ∈ N.primeFactors) (a b : ℕ) :
    p ∣ a + multiplier N a * b ↔ p ∣ a ∧ p ∣ b := by
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases ha : p ∣ a
  · have hc : ¬p ∣ multiplier N a := by
      intro h
      obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff id).mp h
      have hq' := mem_filter.mp hq
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq'.1)).mp hpq
      exact hq'.2 ha
    simp only [Nat.dvd_add_right ha,pp.dvd_mul,hc,ha,true_and,false_or]
  · have hc : p ∣ multiplier N a :=
      dvd_prod_of_mem id (mem_filter.mpr ⟨hp,ha⟩)
    rw [Nat.dvd_add_left (dvd_mul_of_dvd_left hc b)]
    simp [ha]

theorem combine (N a : ℕ) {r : ℕ} (b : Fin r → ℕ) :
    ∃ c : Fin r → ℕ, ∀ p ∈ N.primeFactors,
      p ∣ a+(∑ i,c i*b i) ↔ p ∣ a ∧ ∀ i, p ∣ b i := by
  induction r generalizing a with
  | zero => exact ⟨fun i => i.elim0,by simp⟩
  | succ r ih =>
    let v := multiplier N a
    obtain ⟨c,hc⟩ := ih (a+v*b 0) (fun i => b i.succ)
    refine ⟨Fin.cons v c,?_⟩
    intro p hp
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Nat.add_assoc,hc p hp,Fin.forall_fin_succ]
    simp only [v,divisors hp,and_assoc]

theorem unit_coefficient {N : ℕ} (hN : N ≠ 0) (a : ℕ) {r : ℕ} (b : Fin r → ℕ)
    (h : ∀ p ∈ N.primeFactors, ¬(p ∣ a ∧ ∀ i, p ∣ b i)) :
    ∃ c : Fin r → ℕ, (a+∑ i,c i*b i).Coprime N := by
  obtain ⟨c,hc⟩ := combine N a b
  refine ⟨c,?_⟩
  apply Nat.coprime_of_dvd
  intro p pp h1 h2
  have hm := Nat.mem_primeFactors.mpr ⟨pp,h2,hN⟩
  exact h p hm ((hc p hm).mp h1)

end Green18PrimitiveShear

#print axioms Green18PrimitiveShear.unit_coefficient
