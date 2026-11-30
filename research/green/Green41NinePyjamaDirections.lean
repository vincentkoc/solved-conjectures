import Green41RotatedStripeProjection
import Green41PyjamaIntegralColumns

/-! # The nine directions of Malikiosis, Matolcsi and Ruzsa -/

noncomputable section

namespace Green41NinePyjamaDirections

open Complex Finset Green41RotatedStripeProjection Green41PyjamaPhaseRows
open scoped ComplexConjugate

def root (j : Fin 3) : ℂ :=
  ![(1:ℂ),⟨-1/2,Real.sqrt 3/2⟩,⟨-1/2,-Real.sqrt 3/2⟩] j

def turn : ℂ := ⟨1/3,2*Real.sqrt 2/3⟩

def layer (i : Fin 3) : ℂ := ![(1:ℂ),turn,conj turn] i

def normal (i j : Fin 3) : ℂ := layer i*root j

theorem root_sum : ∑ j,root j = 0 := by
  simp [Fin.sum_univ_succ,root]
  apply Complex.ext <;> simp <;> ring

theorem root_unit (j : Fin 3) : normSq (root j)=1 := by
  fin_cases j <;> norm_num [root,normSq_apply] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem layer_unit (i : Fin 3) : normSq (layer i)=1 := by
  have ht : normSq turn=1 := by
    norm_num [turn,normSq_apply]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  fin_cases i <;> simp [layer,ht]

theorem normal_unit (i j : Fin 3) : normSq (normal i j)=1 := by simp [normal,root_unit,layer_unit]

theorem row_zero (x : ℂ) (i : Fin 3) : ∑ j,proj (normal i j) x=0 := by
  change ∑ j, (conj (layer i*root j)*x).re=0
  simp only [← Complex.re_sum,← Finset.sum_mul,← map_sum,← Finset.mul_sum,root_sum,mul_zero,map_zero,zero_mul,zero_re]

theorem column_eq (x : ℂ) (j : Fin 3) :
    3*(proj (normal 1 j) x+proj (normal 2 j) x)=2*proj (normal 0 j) x := by
  have eq : (3:ℂ)*(normal 1 j+normal 2 j)=2*normal 0 j := by
    have sum : 3*(turn+conj turn)=(2:ℂ) := by apply Complex.ext <;> norm_num [turn,Complex.mul_re,Complex.mul_im]
    change 3*(turn*root j+conj turn*root j)=2*(1*root j)
    rw [←add_mul,←mul_assoc,sum,one_mul]
  have same := congrArg (fun u => proj u x) eq
  simpa only [← ofReal_ofNat,scale,add] using same

theorem hit (x : ℂ) : ∃ i j, Near (2/7) (proj (normal i j) x) := by
  obtain ⟨j,h|h|h⟩ := Green41PyjamaIntegralColumns.hits _ _ _ (row_zero x 0) (row_zero x 1)
    (row_zero x 2) (column_eq x)
  · exact ⟨0,j,h⟩
  · exact ⟨1,j,h⟩
  · exact ⟨2,j,h⟩

end Green41NinePyjamaDirections

#print axioms Green41NinePyjamaDirections.hit
