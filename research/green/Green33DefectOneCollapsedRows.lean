import Green33DefectOneHallFibers
import Green33DefectOneCoprimeProjections

/-! Collapsing the first coordinate kills a mask with uniform
second-coordinate marginal in the integral fibre quotient. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

theorem whole_rows:reduceRows E F (whole (E×F))=0:=by
  apply (reduced_zero_iff _).mpr
  intro e a b
  simp [whole,vector_coeff]

theorem singular_row:reduceRows E F (push (AddMonoidHom.inr E F) (whole F))=0:=by
  apply (reduced_zero_iff _).mpr
  intro e a b
  simp only [push_coeff,sum_filter,AddMonoidHom.inr_apply,Prod.mk.injEq,whole,vector_coeff]
  by_cases h:0=e <;> simp [h]

theorem collapsed_rows (B:Mask (E×F)) (n:ℕ) (ann:∀ x:E,n • x=0)
    (bij:Function.Surjective (scale n F))
    (uniform:∀ a b:F,(push (AddMonoidHom.snd E F) B).coeff a=(push (AddMonoidHom.snd E F) B).coeff b):
    reduceRows E F (push (scale n _) B)=0:=by
  let π:=AddMonoidHom.snd E F
  let ι:=AddMonoidHom.inr E F
  have eq:scale n (E×F)=ι.comp ((scale n F).comp π):=by
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change (n • x,n • y)=(0,n • y)
    rw [ann]
  have flat:push π B=((push π B).coeff 0:Mask F)*whole F:=by
    ext z;rw [scalar_coeff,whole,vector_coeff,mul_one];exact uniform z 0
  rw [eq,←push_comp,←push_comp,flat,map_mul,map_intCast,push_whole _ bij]
  simp only [map_mul,map_natCast,map_intCast,ι,singular_row,mul_zero]

theorem whole_factor (C:ℕ) (positive:0<C) (cp:C.Coprime (Fintype.card E))
    (disj:(Fintype.card F).Coprime (Fintype.card E))
    (A B U V:Mask (E×F)) (L:ℤ)
    (law:A^2+U+(B^2+V)=(C:Mask (E×F))+(L:Mask (E×F))*whole _)
    (ab:reduceRows E F (A*B)=0) (av:reduceRows E F (A*V)=0)
    (ub:reduceRows E F (U*B)=0) (uv:reduceRows E F (U*V)=0)
    (b:∀ x y:F,(push (AddMonoidHom.snd E F) B).coeff x=(push (AddMonoidHom.snd E F) B).coeff y)
    (v:∀ x y:F,(push (AddMonoidHom.snd E F) V).coeff x=(push (AddMonoidHom.snd E F) V).coeff y):
    ∀ (e:E) (s t:F),B.coeff (e,s)=B.coeff (e,t):=by
  let n:=Fintype.card E
  have bij:Function.Surjective (scale n F):=by
    rw [←Nat.card_eq_fintype_card] at disj
    exact disj.nsmul_right_bijective.surjective
  have h:=congrArg (reduceRows E F) law
  simp only [map_pow,map_add,map_mul,map_intCast,map_natCast,whole_rows,mul_zero,add_zero] at h
  simp only [map_mul] at ab av ub uv
  obtain ⟨idem,zero⟩:=partial_idempotent (R:=FiberRing E F) (reduceRows E F A) (reduceRows E F B) (reduceRows E F U) (reduceRows E F V) (C:FiberRing E F) h ab av ub uv
  apply uniform_from_product C n positive Fintype.card_pos cp disj (A^2+U) B (by simpa only [map_add,map_pow] using idem) _ (by simpa only [map_add,map_pow] using zero)
  have eq:=congrArg ((reduceRows E F).comp (push (scale n (E×F)))) law
  have b0:=collapsed_rows B n (fun x=>card_nsmul_eq_zero) bij b
  have v0:=collapsed_rows V n (fun x=>card_nsmul_eq_zero) bij v
  have flat:reduceRows E F (push (scale n (E×F)) (whole (E×F)))=0:=by
    rw [scale_rows_eq _ n (by rw [←Nat.card_eq_fintype_card] at disj;exact disj.nsmul_right_bijective),whole_rows,map_zero]
  simp only [RingHom.comp_apply,map_add,map_pow,map_mul,map_intCast,map_natCast,b0,v0,flat,zero_pow (by decide :2≠0),add_zero,mul_zero] at eq
  simpa only [map_add,map_pow] using eq

#print axioms collapsed_rows
#print axioms whole_factor
end
end Green33FiniteDefectOne
