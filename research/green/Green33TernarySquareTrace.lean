import Mathlib

/-! Separation of consecutive integer squares turns a narrow ternary
character window into a single squared value. Two traces then restrict
the common square by divisibility. -/
namespace Green33TernaryDeficit

theorem square_lock (k H a b : ℤ) (pos : 0≤H) (large : 100*(H+6)^2≤k)
    (wa : |a^2-(4*k+1)|≤4*(H+4)) (wb : |b^2-(4*k+1)|≤4*(H+4)) : a^2=b^2 := by
  have lock (x y:ℤ) (wx:|x^2-(4*k+1)|≤4*(H+4)) (wy:|y^2-(4*k+1)|≤4*(H+4))
      (lt:|x| < |y|) : False := by
    obtain ⟨xl,_⟩:=abs_le.mp wx
    obtain ⟨_,yu⟩:=abs_le.mp wy
    have sep:4*(H+4)≤|x|:=by
      by_contra! small
      have sq:=mul_self_le_mul_self (abs_nonneg x) small.le
      nlinarith only [sq,sq_abs x,xl,large,pos,sq_nonneg H]
    have one:|x|+1≤|y|:=by omega
    have sq:=mul_self_le_mul_self (by linarith only [abs_nonneg x]:0≤|x|+1) one
    nlinarith only [sq,sq_abs x,sq_abs y,xl,yu,sep]
  rcases lt_trichotomy |a| |b| with lt|eq|gt
  · exact (lock a b wa wb lt).elim
  · calc a^2=|a|^2:=(sq_abs a).symm
         _=|b|^2:=congrArg (fun z:ℤ=>z^2) eq
         _=b^2:=sq_abs b
  · exact (lock b a wb wa gt).elim

/-- The first trace gives the divisibility and the second fixes the
order. The special cases correspond to whether the set includes zero. -/
theorem trace_cutoff (k q H h e : ℤ) (hp : 0<h) (ep : e=0 ∨ e=1)
    (nn : 0≤H) (large : 100*(H+6)^2≤k) (kp : 0≤k)
    (lower : 2*q≤k^2+2) (upper : k^2≤2*q+H)
    (window : |h^2-(4*k+1)|≤4*(H+4))
    (first : h ∣ q*(2*e+1)-(2*k+1))
    (second : q*(4*k+4*e+1-h^2)=(2*k+1)^2-h^2) : k≤1000 := by
  obtain ⟨wl,wu⟩:=abs_le.mp window
  have qlarge:8*H+24<q:=by
    have k2:k≤k^2:=by nlinarith only [mul_nonneg kp (show 0≤k-1 by nlinarith only [large,nn,sq_nonneg H])]
    nlinarith only [k2,upper,large,nn,sq_nonneg H]
  have eq:4*k+4*e+1-h^2=8:=by
    rcases lt_trichotomy (4*k+4*e+1-h^2) 8 with lt|eq|gt
    · have b:=mul_le_mul_of_nonneg_left (show 4*k+4*e+1-h^2≤7 by omega) (show 0≤q by omega)
      nlinarith only [b,second,lower,wu,qlarge,nn]
    · exact eq
    · have b:=mul_le_mul_of_nonneg_left (show 9≤4*k+4*e+1-h^2 by omega) (show 0≤q by omega)
      nlinarith only [b,second,upper,wl,qlarge]
  rw [eq] at second
  have o:k^2=2*q+e-2:=by nlinarith only [second,eq]
  obtain ⟨t,ht⟩:=first
  rcases ep with rfl|rfl
  · have d:h∣63:=by
      refine ⟨h^3+14*h-16*h-32*t,?_⟩
      linear_combination (norm:=ring_nf) -32*ht-16*o+(4*k+h^2-9)*eq
    have bound:=Int.le_of_dvd (by decide : 0<(63:ℤ)) d
    nlinarith only [eq,mul_self_le_mul_self hp.le bound]
  · have d:h∣5:=by
      refine ⟨3*h^3+18*h-16*h-32*t,?_⟩
      linear_combination (norm:=ring_nf) -32*ht-48*o+(3*(4*k+h^2+3)-16)*eq
    have bound:=Int.le_of_dvd (by decide : 0<(5:ℤ)) d
    nlinarith only [eq,mul_self_le_mul_self hp.le bound]

#print axioms square_lock
#print axioms trace_cutoff
end Green33TernaryDeficit
