import Green51ReciprocalEllipticFibres

/-! # Counting the vertical slices of a binary elliptic curve -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticElliptic

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem translated_equation (c x w : K) (nx : x≠0) :
    (binaryCurve c).toAffine.Equation x (x*w+c) ↔ w^2+w=x+c/x := by
  rw [equation]
  have left : (x*w+c)^2+x*(x*w+c)=x^2*(w^2+w)+c^2+x*c := by ring_nf <;> reduce_mod_char!
  have right : x^2*(x+c/x)=x^3+x*c := by field_simp
  have cancel (a b v : K) : a+v=b ↔ a=b+v := by
    constructor <;> intro h
    · rw [←h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · rw [h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [left,show x^2*(w^2+w)+c^2+x*c=(x^2*(w^2+w)+x*c)+c^2 by ring,add_left_inj,cancel,←right]
  exact mul_right_inj' (pow_ne_zero 2 nx)

theorem horizontal_count (c x : K) (nx : x≠0) :
    ((univ.filter (fun y : K => (binaryCurve c).toAffine.Equation x y)).card : ℤ)=
      1+Green51QuarticGraphs.additive (x+c/x) := by
  classical
  rw [←quadratic_fibre]
  congr 1
  apply card_bij' (fun y _ => (y+c)/x) (fun w _ => x*w+c)
  · intro y hy
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (translated_equation _ _ _ nx).mp
    have recover : x*((y+c)/x)+c=y := by field_simp <;> ring_nf <;> reduce_mod_char!
    rw [recover]
    exact (mem_filter.mp hy).2
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(translated_equation _ _ _ nx).mpr (mem_filter.mp hw).2⟩
  · intro y _
    field_simp
    <;> ring_nf <;> reduce_mod_char!
  · intro w _
    field_simp
    <;> ring_nf <;> reduce_mod_char!

theorem vertical_count (c : K) :
    (univ.filter (fun y : K => (binaryCurve c).toAffine.Equation 0 y)).card=1 := by
  classical
  have mulzero (y : K) (h : y^2=c^2) : (y-c)^2=0 := by
    calc _ = y^2-c^2 := by ring_nf <;> reduce_mod_char!
         _ = 0 := sub_eq_zero.mpr h
  have eq : univ.filter (fun y : K => (binaryCurve c).toAffine.Equation 0 y)={c} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton,equation,zero_mul,add_zero,zero_pow,
      Nat.ofNat_pos,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
    constructor
    · intro h
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp (mulzero y h))
    · rintro rfl
      rfl
  simp [eq]

end Green51QuarticElliptic

#print axioms Green51QuarticElliptic.translated_equation
#print axioms Green51QuarticElliptic.horizontal_count
#print axioms Green51QuarticElliptic.vertical_count
