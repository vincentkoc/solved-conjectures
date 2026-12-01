import SubprimeTwoRunRotation
import SubprimeTwoRunElimination
import SubprimeTwoRunCertificate

/-! From the six-dimensional partition to the two-even-entry formulation of Conjecture 13. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

theorem classified_no_return (cert : Classified rootBox) (a : Tags) {P Q : ℕ × ℕ}
    (h : ActualRun P Q a.t a.p a.q) (h' : ActualRun Q P a.s a.u a.v) (hne : P.1 ≠ P.2) : False := by
  have hf : feasible a :=
    ⟨h.length_pos,h'.length_pos,h.first_allowed,h.second_allowed,h'.first_allowed,h'.second_allowed⟩
  obtain ⟨j,hb,ht,hj⟩ := represented a hf
  have hχ : chi (values a) = 0 := by
    apply necessary _ (rational_return h h')
    change (P.1:ℚ) ≠ 0
    exact_mod_cast h.positive.1.ne'
  exact allowed_impossible a h h' hne (allowed_refines hj (cert j _ root_valid hb ht hχ))

theorem equal_period_fixed (P : ℕ × ℕ) (hp : PositiveState P) {L : ℕ} (hL : 0<L)
    (hr : Function.IsPeriodicPt step L P) (he : P.1=P.2) : Function.IsFixedPt step P := by
  have hh := period_two_le P hp hL hr
  have hev : Even (P.1+P.2) := ⟨P.1,by omega⟩
  have h := used_times_next P hp
  rw [even_used hev (by omega)] at h
  exact Prod.ext he.symm (by omega)

theorem two_even_classification (cert : Classified rootBox) (P : ℕ × ℕ) (hp : PositiveState P)
    {L : ℕ} (hL : 0<L) (hr : Function.IsPeriodicPt step L P) :
    (evenPlaces P L).card = 2 ↔ P.1=P.2 ∧ Even P.2 ∧ L=2 := by
  have hc (he : P.1=P.2) (k : ℕ) : term P k=P.2 :=
    congrArg Prod.snd ((equal_period_fixed P hp hL hr he).iterate k).eq
  constructor
  · intro hcount
    have he : P.1=P.2 := by
      by_contra hne
      obtain ⟨A,B,a,hd,h,h'⟩ := rotate_even_pair P hL hr hp hne hcount
      exact classified_no_return cert a h h' hd
    have hcard : (evenPlaces P L).card = if Even P.2 then L else 0 := by
      by_cases h : Even P.2 <;> simp [evenPlaces,hc he,h]
    have hnum := hcard.symm.trans hcount
    by_cases hv : Even P.2
    · exact ⟨he,hv,by simpa only [if_pos hv] using hnum⟩
    · simp only [if_neg hv] at hnum
      contradiction
  · rintro ⟨he,hv,rfl⟩
    simp [evenPlaces,hc he,hv]

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.two_even_classification
