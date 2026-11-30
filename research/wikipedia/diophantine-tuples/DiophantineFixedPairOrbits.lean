import DiophantineDescentRoots

/-! # All completions of a fixed positive Diophantine pair -/

namespace DiophantineTuple.RegularDescent

/-- A seed of zero is allowed. Every positive third entry uses the usual
integral square conditions. -/
def Compatible (a b c : ℕ) : Prop := IsSquare (a*c+1) ∧ IsSquare (b*c+1)

private theorem square_root {n : ℕ} (h : IsSquare n) : ∃ r : ℕ, r^2=n := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

theorem compatible_regular {a b c : ℕ} (hab : IsSquare (a*b+1)) (hc : Compatible a b c) :
    Compatible a b (regularExtension a b c) := by
  obtain ⟨r,hr⟩ := square_root hab
  obtain ⟨s,hs⟩ := square_root hc.1
  obtain ⟨t,ht⟩ := square_root hc.2
  rw [regular_value hr hs ht]
  constructor
  · refine ⟨r*s+a*t,?_⟩
    calc
      _ = r^2*s^2+a^2*t^2+2*r*s*a*t := by rw [hr,hs,ht]; ring
      _ = _ := by ring
  · refine ⟨r*t+b*s,?_⟩
    calc
      _ = r^2*t^2+b^2*s^2+2*r*t*b*s := by rw [hr,hs,ht]; ring
      _ = _ := by ring

/-- The roots grow from a finite set of seeds, including the degenerate
seed zero. This identity concerns the actual regular extension in the host. -/
theorem orbit_iff {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) (c : ℕ) :
    Compatible a b c ↔ ∃ e ≤ b, Compatible a b e ∧
      ∃ k : ℕ, (regularExtension a b)^[k] e = c := by
  constructor
  · induction c using Nat.strong_induction_on with
    | h c ih =>
      intro hc
      by_cases hsmall : c ≤ b
      · exact ⟨c,hsmall,hc,0,rfl⟩
      obtain ⟨r,hr'⟩ := square_root hr
      obtain ⟨s,hs⟩ := square_root hc.1
      obtain ⟨t,ht⟩ := square_root hc.2
      obtain ⟨e,u,v,hu,hv,he,hbound⟩ := predecessor ha hab (by omega) hr' hs ht
      have h1 : 1 ≤ 4*a*b := by
        have hb := ha.trans_le hab
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hlt : e < c := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right e h1) hbound
      obtain ⟨i,hi,hci,k,hk⟩ := ih e hlt
        ⟨⟨u,by simpa [pow_two] using hu.symm⟩,⟨v,by simpa [pow_two] using hv.symm⟩⟩
      exact ⟨i,hi,hci,k+1,by rw [Function.iterate_succ_apply',hk,← he]⟩
  · rintro ⟨e,_,he,k,rfl⟩
    induction k with
    | zero => exact he
    | succ k ih => rw [Function.iterate_succ_apply']; exact compatible_regular hr ih

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.compatible_regular
#print axioms DiophantineTuple.RegularDescent.orbit_iff
