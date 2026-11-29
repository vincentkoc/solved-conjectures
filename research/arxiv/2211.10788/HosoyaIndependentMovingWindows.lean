import HosoyaWindowExponentDeterminant

/-! Unconditional rational multiplicative independence on both Hosoya
diagonals, and saturation away from finitely many exponent primes. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset HosoyaPowerIsolation
noncomputable section

private theorem power_of_divisibility (T : Finset Site) (e : Site → ℤ) (k : ℤ)
    (h : ∀ u∈T,k∣e u) : ∃ z : ℚˣ, (∏ u∈T,siteUnit u^e u)=z^k := by
  refine ⟨∏ u∈T,siteUnit u^(e u/k),?_⟩
  rw [←Finset.prod_zpow]
  exact prod_congr rfl (fun u hu => by rw [←zpow_mul,Int.ediv_mul_cancel (h u hu)])

theorem independent_window {n H : ℕ} (room : 4*(H+1)*(H+10)<n) (T : Finset Site)
    (sub : T⊆sites n H) (e : Site → ℤ) :
    (∏ u∈T,siteUnit u^e u)=1 ↔ ∀ u∈T,e u=0 := by
  obtain ⟨D,nz,_,rows⟩ := window_determinant room T sub
  constructor
  · intro h u hu
    have eq := rows e 0 1 (by simpa using h) u hu
    exact (mul_eq_zero.mp (zero_dvd_iff.mp eq)).resolve_left nz
  · intro h
    exact prod_eq_one (fun u hu => by rw [h u hu,zpow_zero])

theorem coprime_window_powers {n H : ℕ} (room : 4*(H+1)*(H+10)<n) (T : Finset Site)
    (sub : T⊆sites n H) :
    ∃ d : ℕ, 0<d ∧ d≤T.card.factorial*(n+H+3)^T.card ∧
      ∀ (e : Site → ℤ) (k : ℤ), k.natAbs.Coprime d →
        ((∃ z : ℚˣ, (∏ u∈T,siteUnit u^e u)=z^k) ↔ ∀ u∈T,k∣e u) := by
  obtain ⟨D,nz,cap,rows⟩ := window_determinant room T sub
  refine ⟨D.natAbs,Int.natAbs_pos.mpr nz,cap,?_⟩
  intro e k cop
  constructor
  · rintro ⟨z,h⟩ u hu
    exact Int.dvd_of_dvd_mul_right_of_gcd_one (rows e k z h u hu) cop
  · exact power_of_divisibility T e k

theorem large_prime_window_powers {n H : ℕ} (room : 4*(H+1)*(H+10)<n) (T : Finset Site)
    (sub : T⊆sites n H) {p : ℕ} (pp : p.Prime) (large : T.card.factorial*(n+H+3)^T.card<p)
    (e : Site → ℤ) :
    (∃ z : ℚˣ, (∏ u∈T,siteUnit u^e u)=z^(p:ℤ)) ↔ ∀ u∈T,(p:ℤ)∣e u := by
  obtain ⟨d,dp,cap,criterion⟩ := coprime_window_powers room T sub
  exact criterion e (p:ℤ) (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dp (cap.trans_lt large)))

#print axioms independent_window
#print axioms coprime_window_powers
#print axioms large_prime_window_powers
end
end Arxiv.«2211.10788».WindowValuations
