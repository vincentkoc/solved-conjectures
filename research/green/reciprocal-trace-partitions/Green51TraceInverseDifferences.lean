import Green51ReciprocalEllipticFibres
import Green51ReciprocalCubeSpectrum

/-! # The trace of the inverse difference at a nonzero displacement -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51QuarticElliptic
open scoped BigOperators Classical

namespace Green51ReciprocalColours

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def rowSum (c h : K) : ℤ :=
  ∑ x : K,additive (c*x⁻¹)*additive (c*(x+h)⁻¹)

theorem rescale (c h : K) (nh : h≠0) : rowSum c h=rowSum (c/h) 1 := by
  classical
  unfold rowSum
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ h nh)
    (fun x : K => additive (c*x⁻¹)*additive (c*(x+h)⁻¹))]
  apply sum_congr rfl
  intro x _
  change additive (c*(h*x)⁻¹)*additive (c*(h*x+h)⁻¹)=_
  rw [show h*x+h=h*(x+1) by ring]
  simp only [mul_inv_rev,div_eq_mul_inv]
  congr 2 <;> ring

theorem origin_correction (b y : K) :
    additive (b*y⁻¹)*additive (b*(y+1)⁻¹)=additive (b*(y^2+y)⁻¹)+
      if y=0 ∨ y=1 then additive b-1 else 0 := by
  by_cases split : y=0 ∨ y=1
  · rcases split with rfl|rfl <;>
      simp [additive,sign_zero,CharTwo.add_self_eq_zero]
  · have yn : y≠0 := fun h => split (Or.inl h)
    have hn : y+1≠0 := by
      intro eq
      exact split (Or.inr (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left eq))
    rw [if_neg split,add_zero,←additive_sum]
    congr 1
    rw [show y^2+y=y*(y+1) by ring]
    field_simp [yn,hn] <;> ring_nf <;> reduce_mod_char!

theorem two_exceptions (b : K) : rowSum b 1=
    (∑ y : K,additive (b*(y^2+y)⁻¹))+2*(additive b-1) := by
  classical
  unfold rowSum
  simp_rw [origin_correction]
  rw [sum_add_distrib]
  congr 1
  have pair : univ.filter (fun y : K => y=0 ∨ y=1)={0,1} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  simp [sum_ite,pair,two_mul] <;> ring

end Green51ReciprocalColours

#print axioms Green51ReciprocalColours.rescale
#print axioms Green51ReciprocalColours.origin_correction
#print axioms Green51ReciprocalColours.two_exceptions
