import ThetaInverseGraphCollisions

/-! The fourth moment of the complete Kloosterman kernel from the energy of the modular inverse graph. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaInverseGraphFourthMoment
open ThetaInverseGraphCollisions (U Pair total invTotal fiber)
open ThetaReciprocalCutoff (kloosterman)
open ThetaFourier (orthog)
variable {p : ℕ} [Fact p.Prime]

lemma conjugate (x : ZMod p) : conj (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,←Circle.coe_inv_eq_conj,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]

def charPair (a b : ZMod p) (t : Pair p) := ZMod.stdAddChar (a*total t+b*invTotal t)

lemma square (a b : ZMod p) : kloosterman a b^2=∑ t : Pair p,charPair a b t := by
  rw [Fintype.sum_prod_type]
  simp only [sq,kloosterman,sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [←AddChar.map_add_eq_mul]
  congr 1
  simp only [total,invTotal,Units.val_inv_eq_inv_val]
  ring

lemma product_sum (t u : Pair p) :
    (∑ a : ZMod p,∑ b : ZMod p,charPair a b t*conj (charPair a b u))=
      if total t=total u ∧ invTotal t=invTotal u then (p:ℂ)^2 else 0 := by
  simp only [charPair,conjugate,←AddChar.map_add_eq_mul]
  have id (a b : ZMod p) : a*total t+b*invTotal t+ -(a*total u+b*invTotal u)=
      (total t-total u)*a+(invTotal t-invTotal u)*b := by ring
  simp only [id,AddChar.map_add_eq_mul,←mul_sum,←sum_mul,orthog,sub_eq_zero]
  by_cases h : total t=total u <;> by_cases e : invTotal t=invTotal u <;> simp [h,e,sq]

lemma sum_swap {A B T : Type*} [Fintype A] [Fintype B] [Fintype T] (f : A → B → T → ℂ) :
    (∑ a,∑ b,∑ t,f a b t)=∑ t,∑ a,∑ b,f a b t := by
  simp_rw [sum_comm (s:=(univ : Finset B)) (t:=(univ : Finset T))]
  rw [sum_comm]

theorem total_moment :
    (∑ a : ZMod p,∑ b : ZMod p,‖kloosterman a b‖^4)=(p:ℝ)^2*∑ t : Pair p,((fiber t).card:ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have expand (a b : ZMod p) : (↑(‖kloosterman a b‖^4):ℂ)=
      ∑ t : Pair p,∑ u : Pair p,charPair a b t*conj (charPair a b u) := by
    rw [show ‖kloosterman a b‖^4=(‖kloosterman a b^2‖)^2 by rw [norm_pow];ring,
        ofReal_pow,←Complex.mul_conj',square,map_sum,sum_mul]
    simp_rw [mul_sum]
  have e (a b : ZMod p) : (↑‖kloosterman a b‖:ℂ)^4=∑ t : Pair p,∑ u : Pair p,charPair a b t*conj (charPair a b u) := by
    simpa only [ofReal_pow] using expand a b
  simp_rw [e]
  rw [sum_swap]
  simp_rw [sum_swap (A:=ZMod p) (B:=ZMod p) (T:=Pair p),product_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [←sum_filter]
  simp only [fiber,sum_const,nsmul_eq_mul,mul_comm]

end Arxiv.«2501.03234».ThetaInverseGraphFourthMoment
#print axioms Arxiv.«2501.03234».ThetaInverseGraphFourthMoment.total_moment
