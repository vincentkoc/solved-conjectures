import SubprimeTwoRunActual
import SubprimeTwoRunDivisor
import SubprimeTwoRunIntegralRow

/-! Eliminating the two unbounded cross families and every listed finite signature on the original step. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

theorem output_two (P : ℕ × ℕ) (hp : PositiveState P) : 2 ≤ (step P).2 := by
  obtain ⟨h₁,h₂⟩ := hp
  exact subprime_two_le _ (by omega)

theorem output_prime (P : ℕ × ℕ) (hp : PositiveState P) (h : used P=1) : (step P).2.Prime := by
  have hprime := used_one_prime P hp h
  simpa [step,subprime_part_of_prime hprime] using hprime

theorem cross_at_runs {P Q : ℕ × ℕ} {n m p q u v : ℕ} (h : ActualRun P Q n p q)
    (h' : ActualRun Q P m u v) (hc : cross m p q u v = true) : False := by
  simp [cross,and_assoc] at hc
  obtain ⟨rfl,rfl,rfl,he⟩ := hc
  have hr := rational_return h h'
  have hpos : (liftPair P).1 ≠ 0 := by
    change (P.1:ℚ) ≠ 0
    exact_mod_cast h.positive.1.ne'
  rcases he with ⟨rfl,hp⟩ | ⟨rfl,hv⟩
  · have hret : (((block (-1/2) 1 (1/3)).comp (block ((-1/2)^n) (1/(p:ℚ)) 1)).apply
        (liftPair P)) = liftPair P := by simpa using hr
    have hp₁ : 1 < p := by
      rcases h.first_allowed with ha | ha
      · contradiction
      · exact ha.1.one_lt
    have h₁ := exceptional_left_divisor hp₁ (necessary hpos hret)
    have hd := used_times_next P h.positive
    rw [h.first_divisor] at hd
    have hprime := used_one_prime (step P) (iterate_positive P h.positive 1) h.second_divisor
    exact cross_left (pow_pos (by decide) _) h₁ (output_two P h.positive) hd hprime _ hret
  · have hret : (((block (-1/2) 1 (1/(v:ℚ))).comp (block ((-1/2)^n) (1/3) 1)).apply
        (liftPair P)) = liftPair P := by simpa using hr
    have hv₁ : 1 < v := by
      rcases h'.second_allowed with ha | ha
      · contradiction
      · exact ha.1.one_lt
    have h₁ := exceptional_right_divisor hv₁ (necessary hpos hret)
    have hprime := output_prime Q h'.positive h'.first_divisor
    have hfin : (step^[3]) Q=P := h'.endpoint
    have hx : 2 ≤ P.1 := hfin ▸ output_two (step Q) (iterate_positive Q h'.positive 1)
    have hz : (step Q).2+P.1=2*P.2 := by
      rw [← hfin]
      have hh := used_times_next ((step^[2]) Q) (iterate_positive Q h'.positive 2)
      rw [h'.averaged 0 (by decide)] at hh
      exact hh.symm
    exact cross_right (pow_pos (by decide) _) h₁ hx hz hprime _ hret

theorem allowed_impossible (a : Tags) {P Q : ℕ × ℕ} (h : ActualRun P Q a.t a.p a.q)
    (h' : ActualRun Q P a.s a.u a.v) (hne : P.1 ≠ P.2) (hs : allowedTags a = true) : False := by
  simp only [allowedTags,Bool.or_eq_true] at hs
  rcases hs with ((hf | hc) | hc)
  · have hd (p : ℕ) (hp : nodeDivisor p) : 0 < p := by
      rcases hp with rfl | hp
      · decide
      · exact hp.1.pos
    have hret := original_return h h'
    have hper : Function.IsPeriodicPt step (a.t+a.s+4) P := hret
    exact finite_impossible a (List.contains_iff_mem.mp hf) P
      (periodic_coprime P h.positive hne (by omega) hper)
      (integral_row a P (hd _ h.first_allowed) (hd _ h.second_allowed)
        (hd _ h'.first_allowed) (hd _ h'.second_allowed) (rational_return h h')) hret
  · exact cross_at_runs h h' hc
  · exact cross_at_runs h' h hc

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.allowed_impossible
