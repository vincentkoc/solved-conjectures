import Green65DyadicFreedom

/-! Odd square roots lift from the residue 1 modulo 8. Dividing two equal
low base-four digits lowers the modulus by two binary places. -/

open Green65DyadicFreedom

namespace Green65DyadicSquareLifts

theorem odd_lift (d : ℤ) (hd : 8 ∣ d-1) (m : ℕ) :
    ∃ z : ℤ, Odd z ∧ 8*(2:ℤ)^m ∣ d-z^2 := by
  induction m with
  | zero => exact ⟨1,by decide,by simpa using hd⟩
  | succ m ih =>
    obtain ⟨z,⟨b,hz⟩,w,hw⟩ := ih
    obtain ⟨v,hv⟩ | ⟨v,hv⟩ := Int.even_or_odd w
    · refine ⟨z,⟨b,hz⟩,v,?_⟩
      rw [hw,hv,pow_succ]
      ring
    · refine ⟨z+4*(2:ℤ)^m,⟨b+2*(2:ℤ)^m,by rw [hz]; ring⟩,
        v-b-(2:ℤ)^m,?_⟩
      rw [hv,hz] at hw
      rw [hz,pow_succ]
      linear_combination hw

theorem hit_of_neighbors (m x y : ℕ) (h : x%8=(y%8+1)%8) :
    Hit (m+3) x y := by
  have d : (8:ℤ) ∣ ((x:ℤ)-y)-1 := by
    have modx : (x:ℤ)%8=(y+1:ℤ)%8 := by omega
    have he := (Int.modEq_iff_dvd).1 (show (y+1:ℤ) ≡ x [ZMOD 8] from modx.symm)
    simpa only [sub_add_eq_sub_sub] using he
  obtain ⟨z,_,hz⟩ := odd_lift ((x:ℤ)-y) d m
  exact (hit_iff_dvd ..).2 ⟨z,by simpa only [pow_add,show (2:ℤ)^3=8 by norm_num,mul_comm] using hz⟩

theorem strip (n r x y : ℕ) : Hit (n+2) (4*x+r) (4*y+r) ↔ Hit n x y := by
  rw [hit_iff_dvd,hit_iff_dvd]
  constructor
  · rintro ⟨z,w,h⟩
    push_cast at h
    rw [pow_add] at h
    have even : Even z := by
      rcases Int.even_or_odd z with h'|⟨v,hv⟩
      · exact h'
      · rw [hv] at h
        have bad : 4*((x:ℤ)-y-v^2-v-(2:ℤ)^n*w)=1 := by linear_combination h
        omega
    obtain ⟨v,hv⟩ := even
    refine ⟨v,w,?_⟩
    rw [hv] at h
    linarith only [h]
  · rintro ⟨z,w,h⟩
    refine ⟨2*z,w,?_⟩
    push_cast
    rw [pow_add]
    linear_combination 4*h

theorem strip_sixteen (n r x y : ℕ) : Hit (n+4) (16*x+r) (16*y+r) ↔ Hit n x y := by
  rw [show n+4=(n+2)+2 by omega,show 16*x+r=4*(4*x)+r by omega,
    show 16*y+r=4*(4*y)+r by omega,strip]
  simpa only [add_zero] using strip n 0 x y

end Green65DyadicSquareLifts
