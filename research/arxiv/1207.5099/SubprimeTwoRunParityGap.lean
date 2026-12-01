import SubprimeTwoRunActual

/-! The parity shape of a gap between even entries on an original subprime orbit. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

abbrev atState (P : ℕ × ℕ) (i : ℕ) := (step^[i]) P
abbrev term (P : ℕ × ℕ) (i : ℕ) := (atState P i).2

theorem term_first_after (P : ℕ × ℕ) (i : ℕ) : (atState P (i+1)).1 = term P i := by
  unfold atState; rw [Function.iterate_succ_apply']; rfl

theorem odd_output {P : ℕ × ℕ} (hs : Odd (P.1+P.2)) : Odd (step P).2 :=
  hs.of_dvd_nat (subprime_dvd _)

theorem odd_used {P : ℕ × ℕ} (hs : Odd (P.1+P.2)) (hp : PositiveState P) : nodeDivisor (used P) := by
  unfold used divisor
  split
  next => exact Or.inl rfl
  next =>
    obtain ⟨h₁,h₂⟩ := hp
    exact Or.inr ⟨Nat.minFac_prime (by omega),hs.ne_two_of_dvd_nat (Nat.minFac_dvd _)⟩

theorem even_used {P : ℕ × ℕ} (hs : Even (P.1+P.2)) (hp : 2 < P.1+P.2) : used P=2 := by
  have hd := hs.two_dvd
  have hn : ¬(P.1+P.2).Prime := by
    intro h
    have := (Nat.dvd_prime h).mp hd
    omega
  simpa [used,divisor,hn] using (Nat.minFac_eq_two_iff _).mpr hd

theorem period_two_le (P : ℕ × ℕ) (h : PositiveState P) {L : ℕ} (hL : 0<L)
    (hr : Function.IsPeriodicPt step L P) : 2≤P.1 ∧ 2≤P.2 := by
  let j := 2*L-2
  have he : j+2=2*L := by dsimp [j]; omega
  have hret : step (step (atState P j)) = P := by
    have hh := (hr.const_mul 2).eq
    rw [← he,show j+2=2+j by omega,Function.iterate_add_apply] at hh
    exact hh
  have hj := iterate_positive P h j
  have hj' := iterate_positive P h (j+1)
  rw [Function.iterate_succ_apply'] at hj'
  rw [← hret]
  have hh (S : ℕ × ℕ) (hS : PositiveState S) : 2 ≤ (step S).2 := by
    obtain ⟨ha,hb⟩ := hS
    exact subprime_two_le _ (by omega)
  exact ⟨hh _ hj,hh _ hj'⟩

theorem gap_run {P : ℕ × ℕ} {d : ℕ} (hd : 0 < d) (hpos : PositiveState P)
    (hge : ∀ k, 2 ≤ (atState P k).1 ∧ 2 ≤ term P k)
    (h₁ : Odd P.1) (h₂ : Even P.2) (hend : Even (term P d))
    (hm : ∀ k, 0<k → k<d → Odd (term P k)) :
    ActualRun P (atState P d) (d-2) (used P) (used (step P)) := by
  have hs := h₁.add_even h₂
  have ha := odd_output hs
  have hb : Odd ((step P).1+(step P).2) := h₂.add_odd ha
  have hc := odd_output hb
  have hd₁ : d≠1 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ha) hend
  have hd₂ : d≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hc) hend
  refine ⟨hpos,by omega,rfl,rfl,odd_used hs hpos,odd_used hb (iterate_positive P hpos 1),?_,?_⟩
  · intro i hi
    have ha' := hm (i+1) (by omega) (by omega)
    have hb' := hm (i+2) (by omega) (by omega)
    have heq : (atState P (i+2)).1 = term P (i+1) := term_first_after P (i+1)
    have he : Even ((atState P (i+2)).1+(atState P (i+2)).2) := heq ▸ ha'.add_odd hb'
    obtain ⟨hx,hy⟩ := hge (i+2)
    apply even_used he
    change 2 < (atState P (i+2)).1+term P (i+2)
    omega
  · rw [show d-2+2=d by omega]

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.gap_run
