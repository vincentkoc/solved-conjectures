import Green33DefectOneCollapsedRows

/-! Quotients of coprime sizes combine surjectively. Uniformity along
one factor makes the opposite marginal divisible by the fibre size. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G E F:Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup F]
    [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] [DecidableEq F] in
theorem coprime_product (π:G→+E) (ρ:G→+F) (p:Function.Surjective π) (q:Function.Surjective ρ)
    (cp:(Fintype.card E).Coprime (Fintype.card F)):Function.Surjective (π.prod ρ):=by
  rintro ⟨u,v⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at cp
  obtain ⟨a,ha⟩:=cp.nsmul_right_bijective (G:=E) |>.surjective u
  obtain ⟨b,hb⟩:=cp.symm.nsmul_right_bijective (G:=F) |>.surjective v
  obtain ⟨x,hx⟩:=p a
  obtain ⟨y,hy⟩:=q b
  refine ⟨Nat.card F • x+Nat.card E • y,?_⟩
  ext <;> simp only [AddMonoidHom.prod_apply,map_add,map_nsmul,hx,hy]
  · change Nat.card F • a+Nat.card E • π y=u
    change Nat.card F • a=u at ha
    rw [ha,Nat.card_eq_fintype_card,card_nsmul_eq_zero,add_zero]
  · change Nat.card F • ρ x+Nat.card E • b=v
    change Nat.card E • b=v at hb
    rw [hb,Nat.card_eq_fintype_card,card_nsmul_eq_zero,zero_add]

theorem first_marginal (B:Mask (E×F)) (e:E):
    (push (AddMonoidHom.fst E F) B).coeff e=∑ z:F,B.coeff (e,z):=by
  rw [push_coeff,sum_filter,Fintype.sum_prod_type]
  change (∑ x:E,∑ y:F,if x=e then B.coeff (x,y) else 0)=_
  rw [sum_comm]
  simp

theorem row_divisibility (B:Mask (E×F)) (flat:∀ (e:E) (s t:F),B.coeff (e,s)=B.coeff (e,t)) (e:E):
    (Fintype.card F:ℤ)∣(push (AddMonoidHom.fst E F) B).coeff e:=by
  refine ⟨B.coeff (e,0),?_⟩
  rw [first_marginal]
  simp only [fun s:F=>flat e s 0,sum_const,card_univ,nsmul_eq_mul]

#print axioms coprime_product
#print axioms row_divisibility
end
end Green33FiniteDefectOne
