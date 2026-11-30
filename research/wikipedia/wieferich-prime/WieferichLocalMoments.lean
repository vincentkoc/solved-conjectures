import WieferichIntervalMoments

/-! Summing the local progression estimates over the Wieferich lifts. -/
namespace WieferichPrime.BaseDensity
open Finset

noncomputable def signal (p a : ℕ) : ℝ := ∑ t ∈ lifts p, flag (p^2) t a
noncomputable def weight (p : ℕ) : ℝ := ((lifts p).card : ℝ)/(p:ℝ)^2

theorem lift_lt {p t : ℕ} (hp : p.Prime) (ht : t ∈ lifts p) : t < p^2 := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  exact Nat.mod_lt _ (pow_pos hp.pos _)

theorem signal_eq (hp : p.Prime) (a : ℕ) : signal p a = if a%p^2 ∈ lifts p then 1 else 0 := by
  unfold signal
  have hv (t : ℕ) (ht : t ∈ lifts p) : flag (p^2) t a = if a%p^2=t then 1 else 0 := by
    have eqn : a ≡ t [MOD p^2] ↔ a%p^2=t := by
      change a%p^2=t%p^2 ↔ _
      rw [Nat.mod_eq_of_lt (lift_lt hp ht)]
    simp only [flag,eqn]
  rw [sum_congr rfl hv]
  simp

theorem signal_sq (hp : p.Prime) (a : ℕ) : (signal p a)^2 = signal p a := by
  rw [signal_eq hp];split <;> norm_num

theorem single_error (A N : ℕ) {p : ℕ} (hp : p.Prime) :
    |(∑ a ∈ Ico A (A+N), signal p a) - N * weight p| ≤ (lifts p).card := by
  have h := abs_sum_le_sum_abs (fun t => (hits A N (p^2) t:ℝ) - (N:ℝ)/(p:ℝ)^2) (lifts p)
  have hup : (∑ t ∈ lifts p, |(hits A N (p^2) t:ℝ) - (N:ℝ)/(p:ℝ)^2|) ≤ ∑ _t ∈ lifts p, (1:ℝ) := by
    apply sum_le_sum
    intro t _
    simpa using hits_error A N t (pow_pos hp.pos 2)
  have total := h.trans hup
  unfold signal weight
  rw [sum_comm]
  simp only [sum_flag] at *
  rw [sum_sub_distrib] at total
  simpa [mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv] using total

theorem pair_error (A N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    |(∑ a ∈ Ico A (A+N), signal p a * signal q a) - N * (weight p * weight q)| ≤
      (lifts p).card * (lifts q).card := by
  let U := lifts p ×ˢ lifts q
  let term (v : ℕ × ℕ) := ∑ a ∈ Ico A (A+N), flag (p^2) v.1 a * flag (q^2) v.2 a
  let mean := (N:ℝ)/((p:ℝ)^2*(q:ℝ)^2)
  have h (v : ℕ × ℕ) : |term v - mean| ≤ 1 := by
    simpa [term,mean] using mixed_error A N v.1 v.2 (pow_pos hp.pos 2) (pow_pos hq.pos 2)
      (((Nat.coprime_primes hp hq).mpr hne).pow_left 2 |>.pow_right 2)
  have ha := (abs_sum_le_sum_abs (fun v => term v - mean) U).trans
    (sum_le_sum (s:=U) (fun v _ => h v))
  have s : (∑ a ∈ Ico A (A+N), signal p a * signal q a) = ∑ v ∈ U, term v := by
    unfold term
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    simp [U,signal,sum_product,sum_mul,mul_sum]
    exact sum_comm
  rw [s]
  rw [sum_sub_distrib] at ha
  simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_one,U] at ha
  unfold weight mean at *
  convert! ha using 2
  ring

#print axioms WieferichPrime.BaseDensity.signal_eq
#print axioms WieferichPrime.BaseDensity.signal_sq
#print axioms WieferichPrime.BaseDensity.single_error
#print axioms WieferichPrime.BaseDensity.pair_error
end WieferichPrime.BaseDensity
