import RudinPrimarySelection
import RudinUnitaryCount

/-! Two bounds for the number of squares in the original progression, both uniform in its translate. -/

set_option pp.fullNames true

open Finset RudinsConjecture.ResidueBounds

namespace RudinsConjecture.Agreement

theorem two_ranges {N q a t H : ℕ} (hn : 1 < N) (large : N^2 ≤ q)
    (cop : a.Coprime q) (ht : 0 < t) (htN : t ≤ N) (enough : N^2 ≤ (t+1)^16)
    (cap : q ≤ N^H) :
    Q N q a ≤ 4^16*(2*(H+1)) ∨
    ∃ d : ℕ, 0 < d ∧ d ≤ N^4 ∧ a.Coprime d ∧
      Q N q a ≤ (roots d a).card*(2*(t+3)) := by
  have hn₂ : N < N^2 := by nlinarith
  have hq : 0 < q := by omega
  obtain ⟨S,sub,lo,hS⟩ := select_primary_divisor hq (by omega : 1 < N^2) ht
    (by omega : t < N^2) large enough
  let d := subproduct q S
  let m := subproduct q (q.primeFactors \ S)
  have eq : d*m=q := (unitary_partition hq sub).1
  have sep : d.Coprime m := (unitary_partition hq sub).2
  have hd : 0 < d := subproduct_pos sub
  have hm : 0 < m := subproduct_pos sdiff_subset
  have m_le : m ≤ q := eq ▸ Nat.le_mul_of_pos_left _ hd
  have hc : a.Coprime d := cop.of_dvd_right ⟨_,eq.symm⟩
  rcases hS with short|⟨bound,low⟩
  · left
    have ms : m < N^(2*(H+1)+1) :=
      (m_le.trans cap).trans_lt (Nat.pow_lt_pow_right hn (by omega))
    have h := unitary_count_of_power N m d a (H+1) (by omega) hm hd sep (by omega) lo ms
    rw [eq] at h
    exact h.trans (Nat.mul_le_mul_right _ ((subproduct_roots hq cop S sub).trans
      (Nat.pow_le_pow_right (by decide) short)))
  · right
    have ds : d ≤ N^4 := by simpa [←pow_mul] using bound
    refine ⟨d,hd,ds,hc,?_⟩
    have qsmall : q ≤ N^(t+3) := calc
      q ≤ N^2*t^(t+1) := low
      _ ≤ N^2*N^(t+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htN _)
      _ = _ := by rw [←pow_add]; congr 1; omega
    have ms : m < N^(2*(t+3)+1) :=
      (m_le.trans qsmall).trans_lt (Nat.pow_lt_pow_right hn (by omega))
    simpa only [eq] using
      unitary_count_of_power N m d a (t+3) (by omega) hm hd sep (by omega) lo ms

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.two_ranges
