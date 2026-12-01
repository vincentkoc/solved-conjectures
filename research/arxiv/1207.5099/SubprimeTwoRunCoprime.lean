import SubprimeTwoRunDynamics

/-! Consecutive gcds on a periodic orbit of the original subprime step. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def pairGcd (s : ℕ × ℕ) : ℕ := s.1.gcd s.2

theorem subprime_dvd (n : ℕ) : subprimePart n ∣ n := by
  by_cases h : n < 2
  · simp [subprimePart,h]
  · exact ⟨divisor n,by rw [mul_comm,divisor_mul (by omega)]⟩

theorem gcd_step_dvd (s : ℕ × ℕ) : pairGcd (step s) ∣ pairGcd s := by
  let g := pairGcd (step s)
  have h₂ : g ∣ s.2 := Nat.gcd_dvd_left _ _
  have hsum : g ∣ s.1+s.2 := (Nat.gcd_dvd_right _ _).trans (subprime_dvd _)
  exact Nat.dvd_gcd (by simpa using Nat.dvd_sub hsum h₂) h₂

theorem gcd_iterate_dvd (s : ℕ × ℕ) (n : ℕ) : pairGcd ((step^[n]) s) ∣ pairGcd s := by
  induction n with
  | zero => exact dvd_refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (gcd_step_dvd _).trans ih

theorem gcd_period (s : ℕ × ℕ) {L n : ℕ} (hp : Function.IsPeriodicPt step L s) (hn : n ≤ L) :
    pairGcd ((step^[n]) s) = pairGcd s := by
  apply Nat.dvd_antisymm (gcd_iterate_dvd _ _)
  have h := gcd_iterate_dvd ((step^[n]) s) (L-n)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel hn,hp.eq] at h

theorem coprime_prime_at (s : ℕ × ℕ) {L n : ℕ} (hp : Function.IsPeriodicPt step L s) (hn : n ≤ L)
    (ha : 0 < ((step^[n]) s).1) (hb : 0 < ((step^[n]) s).2)
    (hs : Nat.Prime (((step^[n]) s).1 + ((step^[n]) s).2)) : s.1.Coprime s.2 := by
  change pairGcd s = 1
  rw [← gcd_period s hp hn]
  generalize (step^[n]) s = a at *
  have hd : pairGcd a ∣ a.1+a.2 := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rcases (Nat.dvd_prime hs).mp hd with h | h
  · exact h
  · have hc : pairGcd a ≤ a.1 := Nat.gcd_le_left _ ha
    omega

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.coprime_prime_at
