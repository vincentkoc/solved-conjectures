import Mathlib

/-! Four consecutive dyadic layers contain every Schur triple with odd parts in {1,3,5}. -/

namespace Green1DyadicSchurWindows

theorem even_layer (a : ℕ) {i : ℕ} (hi : i ≠ 0) : (a * 2^i) % 2 = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [pow_succ, ← Nat.mul_assoc]
  simp

theorem small_power {t : ℕ} (h : 2^t ≤ 10) : t ≤ 3 := by
  by_contra! H
  have hp : 2^4 ≤ 2^t := Nat.pow_le_pow_right (by decide) H
  omega

theorem normalized {a b c i j k : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (ua : a ≤ 5) (ub : b ≤ 5) (uc : c ≤ 5) (hz : i=0 ∨ j=0 ∨ k=0)
    (h : a*2^i + b*2^j = c*2^k) : i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 := by
  have hapos : 1 ≤ a := by omega
  have hbpos : 1 ≤ b := by omega
  have hcpos : 1 ≤ c := by omega
  have lo (x t : ℕ) (hx : 1 ≤ x) : 2^t ≤ x*2^t := by
    simpa using Nat.mul_le_mul_right (2^t) hx
  by_cases hk : k=0
  · subst k
    simp only [pow_zero, mul_one] at h
    exact ⟨small_power (by have := lo a i hapos; omega),
      small_power (by have := lo b j hbpos; omega), by decide⟩
  have hk' := even_layer c hk
  have parity := congrArg (fun x : ℕ => x%2) h
  change (a*2^i+b*2^j)%2 = (c*2^k)%2 at parity
  rw [Nat.add_mod, hk'] at parity
  have hzero : i=0 ∧ j=0 := by
    rcases hz with hi|hj|hk0
    · refine ⟨hi, ?_⟩
      by_contra hj
      simp only [hi, pow_zero, mul_one, ha, even_layer b hj] at parity
      omega
    · refine ⟨?_,hj⟩
      by_contra hi
      simp only [hj, pow_zero, mul_one, hb, even_layer a hi] at parity
      omega
    · exact (hk hk0).elim
  obtain ⟨rfl,rfl⟩ := hzero
  simp only [pow_zero, mul_one] at h
  exact ⟨by decide, by decide, small_power (by have := lo c k hcpos; omega)⟩

theorem four_layers {a b c i j k : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (ua : a ≤ 5) (ub : b ≤ 5) (uc : c ≤ 5) (h : a*2^i+b*2^j=c*2^k) :
    ∃ t, t ≤ i ∧ t ≤ j ∧ t ≤ k ∧ i ≤ t+3 ∧ j ≤ t+3 ∧ k ≤ t+3 := by
  let t := min i (min j k)
  have hi : t ≤ i := min_le_left ..
  have hj : t ≤ j := (min_le_right ..).trans (min_le_left ..)
  have hk : t ≤ k := (min_le_right ..).trans (min_le_right ..)
  have hz : i-t=0 ∨ j-t=0 ∨ k-t=0 := by dsimp [t]; omega
  have scale (r : ℕ) (hr : t ≤ r) : 2^(r-t)*2^t = 2^r := by rw [← pow_add, Nat.sub_add_cancel hr]
  have reduced : a*2^(i-t)+b*2^(j-t)=c*2^(k-t) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^t)
    simpa only [Nat.add_mul, Nat.mul_assoc, scale i hi, scale j hj, scale k hk] using h
  obtain ⟨u,v,w⟩ := normalized ha hb hc ua ub uc hz reduced
  exact ⟨t,hi,hj,hk,by omega,by omega,by omega⟩

end Green1DyadicSchurWindows
