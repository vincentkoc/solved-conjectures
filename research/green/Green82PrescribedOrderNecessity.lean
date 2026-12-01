import Green82CyclotomicBudget
import Green82RationalCosine

/-! # Necessary cardinality for prescribed prime-power cosine zeros -/

open Polynomial Green82ReciprocalMask Green82RationalCosine

namespace Green82PrescribedOrderNecessity

def charge (q : ℕ) : ℕ := if q=2 then 2 else 1

def cost (E : Finset ℕ) : ℕ := ∏ q ∈ E, q.minFac^(charge q)

def Hits (A : Finset ℤ) (E : Finset ℕ) : Prop :=
  ∀ q ∈ E, ∃ t : ℚ, t ∈ Set.Ico 0 1 ∧ t.den=q ∧ cosineSum A t=0

theorem cost_dvd {A : Finset ℤ} {E : Finset ℕ}
    (hE : ∀ q ∈ E, IsPrimePow q) (hh : Hits A E) : cost E ∣ 2*A.card := by
  let D := A.sup Int.natAbs
  have hD (a) (ha : a ∈ A) : a.natAbs ≤ D := Finset.le_sup ha
  let P := mask D A
  have hd (q) (hq : q ∈ E) : cyclotomic q ℤ ∣ P := by
    obtain ⟨t,_,ht,hz⟩ := hh q hq
    exact ht ▸ (cyclotomic_iff hD t).1 hz
  have hv (q) (hq : q ∈ E) : (cyclotomic q ℤ)^(charge q) ∣ P := by
    by_cases h : q=2
    · subst q
      obtain ⟨Q,hQ⟩ := hd 2 hq
      rw [cyclotomic_two] at hQ
      have hz : P.eval (-1)=0 := by rw [hQ]; simp
      simpa [charge,cyclotomic_two,P] using half_period_factor hD hz
    · simpa [charge,h] using hd q hq
  let e (q : ℕ) := q.factorization q.minFac - 1
  have hp (q) (hq : q ∈ E) : q.minFac.Prime ∧ q=q.minFac^(e q+1) := by
    have h := hE q hq
    have h' := h.minFac_pow_factorization_eq
    have hn : q.factorization q.minFac ≠ 0 := by
      intro h0
      have hlt := h.one_lt
      simp [h0] at h'
      omega
    refine ⟨Nat.minFac_prime h.one_lt.ne',?_⟩
    simpa [e,Nat.sub_add_cancel (show 1 ≤ q.factorization q.minFac by omega)] using h'.symm
  have hh := Green82CyclotomicBudget.eval_cost hp hv
  rw [show P.eval 1=2*(A.card : ℤ) from mass D A] at hh
  exact_mod_cast hh

#print axioms cost_dvd
end Green82PrescribedOrderNecessity
