import HosoyaOddQuarticKernel
import HosoyaQuarticSignPatterns

/-! Uniformity of the last two radical signs over each odd motion and each set of quadratic signs. -/
namespace Arxiv.«2211.10788».QuarticSigns
open Finset MulOpposite
open scoped Classical
noncomputable section

theorem right_pattern_sum {G : Type*} [Group G] [Fintype G] {n : ℕ}
    (bits : G → Fin n → Bool) (W : G → ℝ)
    (flips : ∀ i : Fin n, ∃ h : G, (∀ g, W (g*h)=W g) ∧
      (∀ g j, j < i → bits (g*h) j=bits g j) ∧
      (∀ g, bits (g*h) i= !(bits g i))) (s : Fin n → Bool) :
    (∑ g, if bits g=s then W g else 0)*(2:ℝ)^n=∑ g, W g := by
  let : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G opEquiv
  let B := fun g : Gᵐᵒᵖ => bits g.unop
  let V := fun g : Gᵐᵒᵖ => W g.unop
  have flip (i : Fin n) : ∃ h : Gᵐᵒᵖ, (∀ g,V (h*g)=V g) ∧
      (∀ g j,j < i → B (h*g) j=B g j) ∧ (∀ g,B (h*g) i= !(B g i)) := by
    obtain ⟨h,w,e,f⟩ := flips i
    exact ⟨op h,fun g => w g.unop,fun g => e g.unop,fun g => f g.unop⟩
  have sum := sign_pattern_sum B V flip s
  have reindex (F : G → ℝ) : (∑ x : Gᵐᵒᵖ, F x.unop)=∑ x, F x := Equiv.sum_comp opEquiv.symm F
  rw [←reindex (fun g => if bits g=s then W g else 0),←reindex W]
  exact sum

end
end Arxiv.«2211.10788».QuarticSigns

namespace Arxiv.«2211.10788».QuarticTests.Radicals
open Erdos478.FrobeniusCounts OddHosoyaAction Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} (r : Radicals K)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def lastSigns (g : Aut K) : Fin 2 → Bool := ![r.bits g 3,r.bits g 4]

private theorem neg_bit {x y : K} (ny : y≠0) (sgn : x=y ∨ x= -y) :
    decide (-x=y)= !(decide (x=y)) := by
  have ne : -y≠y := by intro eq; exact ny (by linear_combination -eq/2)
  rcases sgn with e|e <;> simp [e,ne]

theorem KernelFlip.bits_right {r : Radicals K} {f : Aut K →* Motion n} {b : Bool} {h : Aut K}
    (H : KernelFlip r f b h) (g : Aut K) :
    r.bits (g*h) 0=r.bits g 0 ∧ r.bits (g*h) 1=r.bits g 1 ∧ r.bits (g*h) 2=r.bits g 2 ∧
    r.bits (g*h) 3=(if b then r.bits g 3 else !(r.bits g 3)) ∧
    r.bits (g*h) 4=(if b then !(r.bits g 4) else r.bits g 4) := by
  have i : (g*h) r.i=g r.i := by rw [AlgEquiv.mul_apply,H.imaginary]
  have u : (g*h) r.u=g r.u := by rw [AlgEquiv.mul_apply,H.five]
  have v : (g*h) r.v=g r.v := by rw [AlgEquiv.mul_apply,H.eleven]
  refine ⟨congrArg (fun x => decide (x=r.i)) i,congrArg (fun x => decide (x=r.u)) u,
    congrArg (fun x => decide (x=r.v)) v,?_,?_⟩
  · change decide ((g*h) r.a=(if (g*h) r.i=r.i then r.a else r.otherA))=_
    rw [i,AlgEquiv.mul_apply,H.source]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,if_false,map_neg]
      unfold bits
      apply neg_bit (r.reference_ne g 3) (r.signed_image g 3)
    | true => rfl
  · change decide ((g*h) r.b=(if (g*h) r.v=r.v then r.b else r.otherB))=_
    rw [v,AlgEquiv.mul_apply,H.dest]
    cases b with
    | true =>
      simp only [if_true,map_neg]
      unfold bits
      apply neg_bit (r.reference_ne g 4) (r.signed_image g 4)
    | false => rfl

theorem weighted_last_signs [Fintype (Aut K)] (f : Aut K →* Motion n)
    (flips : ∀ b : Bool, ∃ h : Aut K, KernelFlip r f b h)
    (w : Motion n → Bool → Bool → Bool → ℝ) (s : Fin 2 → Bool) :
    let W := fun g => w (f g) (r.bits g 0) (r.bits g 1) (r.bits g 2)
    (∑ g, if r.lastSigns g=s then W g else 0)*4=∑ g, W g := by
  let W := fun g => w (f g) (r.bits g 0) (r.bits g 1) (r.bits g 2)
  have flip (j : Fin 2) : ∃ h : Aut K, (∀ g,W (g*h)=W g) ∧
      (∀ g k, k < j → r.lastSigns (g*h) k=r.lastSigns g k) ∧
      (∀ g, r.lastSigns (g*h) j= !(r.lastSigns g j)) := by
    obtain ⟨h,H⟩ := flips (decide (j=1))
    refine ⟨h,?_,?_,?_⟩
    · intro g
      obtain ⟨i,u,v,_,_⟩ := H.bits_right g
      simp [W,map_mul,H.motion,i,u,v]
    · intro g k lt
      have ej : j=1 := Fin.ext (by omega)
      have ek : k=0 := Fin.ext (by omega)
      subst j; subst k
      exact (H.bits_right g).2.2.2.1
    · intro g
      fin_cases j
      · exact (H.bits_right g).2.2.2.1
      · exact (H.bits_right g).2.2.2.2
  simpa only [show (2:ℝ)^2=4 by norm_num] using QuarticSigns.right_pattern_sum r.lastSigns W flip s

#print axioms weighted_last_signs
end
end Arxiv.«2211.10788».QuarticTests.Radicals
