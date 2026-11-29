import Green33SingleSurplusProfile

/-! A single reflected partner bounds all positive coefficients of a
mixed surplus. Equality of squared norms then determines every coefficient. -/
namespace Green33SparseReflection
open Finset
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Positive-support domination suffices even when the second profile
may have negative entries elsewhere. -/
theorem equal_of_dominates (E F:G→ℤ) (non:∀ z,0≤E z) (t:G)
    (energy:∑ z,F z^2=∑ z,E z^2)
    (dom:∀ z,0<E z → E z≤F (z-t)) : ∀ z,F (z-t)=E z := by
  have shift:(∑ z:G,F (z-t)^2)=∑ z:G,F z^2:=by
    simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-t)) (fun z=>F z^2)
  have le (z:G):E z^2≤F (z-t)^2:=by
    by_cases pos:0<E z
    · have h:=dom z pos
      nlinarith only [mul_nonneg (show 0≤F (z-t)-E z by omega) (show 0≤F (z-t)+E z by omega)]
    have zero:E z=0:=by have h:=non z;omega
    simpa only [zero,zero_pow (by decide : 2≠0)] using sq_nonneg (F (z-t))
  have balance:(∑ z:G,(F (z-t)^2-E z^2))=0:=by rw [sum_sub_distrib,shift,energy,sub_self]
  intro z
  have eq: F (z-t)^2-E z^2=0:=(sum_eq_zero_iff_of_nonneg (fun w _=>sub_nonneg.mpr (le w))).mp balance z (mem_univ z)
  by_cases pos:0<E z
  · have ge:=dom z pos
    by_contra ne
    have lt:E z<F (z-t):=by omega
    nlinarith only [eq,mul_pos (sub_pos.mpr lt) (show 0<F (z-t)+E z by omega)]
  have zero:E z=0:=by have h:=non z;omega
  rw [zero] at eq ⊢
  simpa using eq

/-- A label with only one possible reflected center forces the two
signed profiles to agree at the translate given by that center. -/
theorem one_center_profile (C:Finset G) (E F:G→ℤ) (c t:G) (hc:c∈C)
    (non:∀ z,0≤E z) (energy:∑ z,F z^2=∑ z,E z^2)
    (assoc:∀ w,∑ x∈C,E (w+x)=∑ x∈C,F (w-x))
    (only:∀ z,0<E z → ∀ x∈C,0<F (z-c-x) → c+x=t) :
    ∀ z,F (z-t)=E z := by
  apply equal_of_dominates E F non t energy
  intro z pos
  let w:=z-c
  have lower:E z≤∑ x∈C,F (w-x):=by
    rw [←assoc]
    simpa only [w,sub_add_cancel] using (single_le_sum (f:=fun x=>E (w+x)) (fun x _=>non (w+x)) hc)
  have seen:∃ x∈C,0<F (w-x):=by
    by_contra! h
    have hz:=sum_nonpos (s:=C) h
    omega
  obtain ⟨x,hx,hp⟩:=seen
  have center:=only z pos x hx hp
  have off:∀ y∈C.erase x,F (w-y)≤0:=by
    intro y hy
    by_contra! positive
    have eq:=only z pos y (mem_erase.mp hy).2 positive
    exact (mem_erase.mp hy).1 (add_left_cancel (eq.trans center.symm))
  have tail:=sum_nonpos (s:=C.erase x) off
  have split:=sum_erase_add C (fun y=>F (w-y)) hx
  have atx:w-x=z-t:=by dsimp [w];rw [←center];abel
  rw [atx] at split
  omega

#print axioms equal_of_dominates
#print axioms one_center_profile
end Green33SparseReflection
