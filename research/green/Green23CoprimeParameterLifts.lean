import Mathlib

/-! Lifting a locally primitive residue pair to coprime natural parameters. -/

namespace Green23CoprimeParameterLifts

def LocallyCoprime (L u v : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ L → p ∣ u → ¬p ∣ v

theorem lift {L u v : ℕ} (hL : 0 < L) (h : LocallyCoprime L u v) (B : ℕ) :
    ∃ M N : ℕ, 0 < N ∧ B+N < M ∧ M ≡ u [MOD L] ∧ N ≡ v [MOD L] ∧ M.Coprime N := by
  let N := v+L
  have hN : 0 < N := by dsimp [N]; omega
  have hv : N ≡ v [MOD L] := by simp [N, Nat.ModEq]
  let P := N.primeFactors.filter (fun p ↦ ¬p ∣ L)
  let D := ∏ p ∈ P, p
  have hD : 0 < D := Finset.prod_pos (fun p hp ↦ Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have co : L.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hh.1).coprime_iff_not_dvd.mpr hh.2).symm
  let w := Nat.chineseRemainder co u 1
  let M := w.val+(B+N+1)*(L*D)
  have e : M ≡ w.val [MOD L*D] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have eu := (e.of_dvd (dvd_mul_right L D)).trans w.property.1
  have ed := (e.of_dvd (dvd_mul_left D L)).trans w.property.2
  refine ⟨M,N,hN,?_,eu,hv,?_⟩
  · have hld := Nat.mul_pos hL hD
    dsimp [M]
    have := Nat.le_mul_of_pos_right (B+N+1) hld
    omega
  · by_contra hn
    obtain ⟨p, hp, hpM, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    by_cases hpL : p ∣ L
    · exact h p hp hpL ((eu.dvd_iff hpL).mp hpM) ((hv.dvd_iff hpL).mp hpN)
    · have hpmem : p ∈ P := Finset.mem_filter.mpr ⟨hp.mem_primeFactors hpN hN.ne', hpL⟩
      have hpd : p ∣ D := Finset.dvd_prod_of_mem (fun i : ℕ ↦ i) hpmem
      exact hp.not_dvd_one ((ed.dvd_iff hpd).mp hpM)

end Green23CoprimeParameterLifts
