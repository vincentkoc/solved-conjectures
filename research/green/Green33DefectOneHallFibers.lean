import Green33DefectOneHallDescent

/-! If the second partial term vanishes after collapsing the first
coordinate, the tile on the opposite side is constant on each fibre. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

theorem uniform_from_product (C n:ℕ) (positive:0<C) (pos:0<n) (cp:C.Coprime n)
    (unit:(Fintype.card F).Coprime n) (P B:Mask (E×F))
    (idem:(reduceRows E F P)^2=C*(reduceRows E F P))
    (flat:reduceRows E F (push (scale n _) P)=C)
    (zero:reduceRows E F P*reduceRows E F B=0):
    ∀ (e:E) (s t:F),B.coeff (e,s)=B.coeff (e,t):=by
  have scalar:reduceRows E F P=C:=(hall_descent C P idem n pos cp unit).symm.trans flat
  rw [scalar] at zero
  have van:reduceRows E F ((C:Mask (E×F))*B)=0:=by
    simpa only [map_mul,map_natCast] using zero
  intro e s t
  have h:=(reduced_zero_iff _).mp van e s t
  rw [show (C:Mask (E×F))=((C:ℤ):Mask (E×F)) by simp,scalar_coeff,scalar_coeff] at h
  exact mul_left_cancel₀ (show (C:ℤ)≠0 by exact_mod_cast positive.ne') h

theorem partial_idempotent {R:Type*} [CommRing R] (A B U V C:R)
    (law:A^2+U+(B^2+V)=C) (ab:A*B=0) (av:A*V=0) (ub:U*B=0) (uv:U*V=0):
    (A^2+U)^2=C*(A^2+U) ∧ (A^2+U)*B=0:=by
  constructor
  · linear_combination (A^2+U)*law - A*B*ab-A*av-B*ub-uv
  · linear_combination A*ab+ub

#print axioms uniform_from_product
#print axioms partial_idempotent
end
end Green33FiniteDefectOne
