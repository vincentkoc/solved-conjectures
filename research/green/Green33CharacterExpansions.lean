import Mathlib

/-! Finite real-weighted character expansions. Indices may repeat
characters, which lets local prime factors multiply without choosing
a parametrization of the character group. -/
namespace Green33Primitive
open Finset
open scoped Classical
variable {G:Type} [AddCommGroup G]

def expansion (f:G→ℂ) (C:ℝ):Prop:=
  ∃ (I:Type) (_:Fintype I) (w:I→ℝ) (χ:I→AddChar G ℂ),
    (∀ x,f x=∑ i,(w i:ℂ)*χ i x) ∧ (∑ i,|w i|)≤C

theorem expansion_one : expansion (fun _x:G=>(1:ℂ)) 1 := by
  exact ⟨Unit,inferInstance,fun _=>1,fun _=>0,by simp,by simp⟩

theorem expansion_mul (f g:G→ℂ) (C D:ℝ) (u:expansion f C) (v:expansion g D) :
    expansion (fun x=>f x*g x) (C*D) := by
  obtain ⟨I,_,w,χ,fw,cw⟩:=u
  obtain ⟨J,_,z,ψ,gz,dz⟩:=v
  refine ⟨I×J,inferInstance,fun t=>w t.1*z t.2,fun t=>χ t.1+ψ t.2,?_,?_⟩
  · intro x
    dsimp only
    rw [fw,gz,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _;rw [mul_sum]
    apply sum_congr rfl
    intro j _;simp only [Complex.ofReal_mul,AddChar.add_apply];ring
  simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul]
  exact mul_le_mul cw dz (sum_nonneg (fun _ _=>abs_nonneg _)) ((sum_nonneg (fun _ _=>abs_nonneg _)).trans cw)

theorem expansion_prod {T:Type} (S:Finset T) (f:T→G→ℂ) (c:T→ℝ)
    (local_exp:∀ p∈S,expansion (f p) (c p)) :
    expansion (fun x=>∏ p∈S,f p x) (∏ p∈S,c p) := by
  induction S using Finset.induction_on with
  | empty=>simpa using (expansion_one (G:=G))
  | @insert p S out ih=>
    simp only [prod_insert out]
    exact expansion_mul _ _ _ _ (local_exp p (mem_insert_self ..)) (ih (fun q h=>local_exp q (mem_insert_of_mem h)))

/-- Real Fourier weight of the indicator of a nonzero quotient
residue, including the trivial character. -/
theorem expansion_nonzero {p:ℕ} [NeZero p] (π:G→+ZMod p):
    expansion (fun x=>if π x=0 then 0 else 1) (2*(1-(p:ℝ)⁻¹)) := by
  let I:=AddChar (ZMod p) ℂ
  let w (χ:I):ℝ:=(if χ=0 then 1 else 0)-(p:ℝ)⁻¹
  let z:I:=0
  have pos:0<(p:ℝ):=by exact_mod_cast (NeZero.pos p)
  have le:1≤(p:ℝ):=by exact_mod_cast (NeZero.pos p)
  have eqcard:Fintype.card I=p:=AddChar.card_eq.trans (ZMod.card p)
  refine ⟨I,inferInstance,w,fun χ=>χ.compAddMonoidHom π,?_,?_⟩
  · intro x
    simp only [w,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,AddChar.compAddMonoidHom_apply,
      sub_mul,sum_sub_distrib,←mul_sum]
    have main:(∑ χ:I,((if χ=0 then 1 else 0:ℝ):ℂ)*χ (π x))=1:=by
      simp [apply_ite,ite_mul]
      rfl
    rw [main,AddChar.sum_apply_eq_ite,ZMod.card]
    split_ifs with h <;> simp [NeZero.ne p]
  have rem:=sum_erase_add (univ:Finset I) (fun χ=>|w χ|) (mem_univ z)
  have other:(∑ χ∈(univ:Finset I).erase z,|w χ|)=((univ.erase z).card:ℝ)*(p:ℝ)⁻¹:=by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro χ h
    have ne:χ≠0:=(mem_erase.mp h).1
    simp [w,ne,abs_of_pos pos]
  have atzero:|w z|=1-(p:ℝ)⁻¹:=by
    rw [show w z=1-(p:ℝ)⁻¹ from by simp [w,z],abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ le))]
  have count:=card_erase_add_one (mem_univ z)
  rw [card_univ,eqcard] at count
  have numeric:((univ.erase z).card:ℝ)+1=p:=by exact_mod_cast count
  rw [←rem,other,atzero]
  have one: (p:ℝ)*(p:ℝ)⁻¹=1:=mul_inv_cancel₀ pos.ne'
  nlinarith only [congrArg (·*(p:ℝ)⁻¹) numeric,one]

#print axioms expansion_one
#print axioms expansion_mul
#print axioms expansion_prod
#print axioms expansion_nonzero
end Green33Primitive
