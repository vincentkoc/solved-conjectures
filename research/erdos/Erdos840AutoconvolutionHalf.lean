import Erdos840AutoconvolutionFinite
import FormalConjectures.OptimizationConstants.«1a»

/-! The same smoothed integer sets tested against Tao's optimization constant 1a. -/
namespace Erdos840Green35
open Finset MeasureTheory
open scoped Pointwise Convolution ENNReal

private theorem raw_memLp (A : Finset ℕ) (L w : ℝ) : MemLp (raw A L w) 2 := by
  apply memLp_finsetSum
  intro a _
  exact memLp_indicator_const 2 measurableSet_Ico (1:ℝ) (Or.inr measure_Ico_lt_top.ne)

private theorem shifted_product (f : ℝ→ℝ) (t a : ℝ) :
    (∫ x,f (t-x+a)*f (x+a))=(f ⋆ f) (t+2*a) := by
  change _=∫ x,f x*f (t+2*a-x)
  rw [←integral_add_right_eq_self (fun x => f x*f (t+2*a-x)) a]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro x
  rw [show t+2*a-(x+a)=t-x+a by ring,mul_comm]

/-- Finite upper estimate on the half-length normalization `C1a`. Taking
its supremum uses the actual pointwise convolution and the defining interval
integral for an explicit square-integrable test function. -/
theorem finite_C1a (A : Finset ℕ) (N h : ℕ) (hp : 0<h) (nonempty : A.Nonempty)
    (sub : A⊆Icc 1 N) :
    Constant1a.C1a ≤
      4*((N:ℝ)+h)*((h:ℝ)+(((A.card+1).choose 2-(A+A).card:ℕ):ℝ))/(h*(A.card:ℝ)^2) := by
  let L := 2*((N:ℝ)+h)
  let w := (h:ℝ)/L
  let f := raw A L w
  let g (x : ℝ) := f (x+1/4)
  let D : ℝ := ((A.card+1).choose 2-(A+A).card:ℕ)
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have lp : 0<L := by dsimp [L];positivity
  have wp : 0<w := div_pos hr lp
  have kp : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr nonempty
  have gn : 0≤g := fun x => raw_nonneg ..
  have gm : MemLp g 2 := (raw_memLp A L w).comp_measurePreserving (measurePreserving_add_right volume (1/4:ℝ))
  have zero (x : ℝ) (out : x∉Set.Ioc (-1/4:ℝ) (1/4)) : g x=0 := by
    dsimp only [g,f,raw]
    apply sum_eq_zero
    intro a ha
    rw [box_value,if_neg]
    rintro ⟨lo,hi⟩
    obtain ⟨ap,an⟩ := mem_Icc.mp (sub ha)
    have ap' : (0:ℝ)<a := by exact_mod_cast (by omega : 0<a)
    have an' : (a:ℝ)≤N := by exact_mod_cast an
    apply out
    constructor
    · linarith [(div_pos ap' lp).trans_le lo]
    · dsimp only [w] at hi
      rw [←add_div,lt_div_iff₀ lp] at hi
      dsimp only [L] at hi lp
      by_contra! high
      nlinarith [mul_le_mul_of_nonneg_right (show (1/4:ℝ)≤x by linarith) lp.le]
  have mass : (∫ x in (-1/4:ℝ)..(1/4),g x)=A.card*w := by
    rw [intervalIntegral.integral_of_le (by norm_num),setIntegral_eq_integral_of_forall_compl_eq_zero zero]
    change (∫ x,f (x+1/4))=_
    rw [integral_add_right_eq_self]
    exact integral_raw _ _ _ wp.le
  let peaks := {v : ℝ | ∃ t∈Set.Icc (-1/2:ℝ) (1/2),(∫ x,g (t-x)*g x)=v}
  have pne : peaks.Nonempty := ⟨_,0,by norm_num,rfl⟩
  have upper : sSup peaks≤w*(2*(h+D)) := by
    apply csSup_le pne
    rintro _ ⟨t,_,rfl⟩
    change (∫ x,f (t-x+1/4)*f (x+1/4))≤_
    rw [shifted_product]
    exact raw_bound A L lp h _
  unfold Constant1a.C1a
  apply Real.sSup_le
  · intro C hC
    have bound := hC gn gm
    rw [mass] at bound
    change C*((A.card:ℝ)*w)^2≤ sSup peaks at bound
    have cap := bound.trans upper
    have kpos := sq_pos_of_pos (mul_pos kp wp)
    have div := (le_div_iff₀ kpos).mpr cap
    apply div.trans_eq
    dsimp only [w,L,D]
    field_simp
    ring
  · positivity

#print axioms finite_C1a
end Erdos840Green35
