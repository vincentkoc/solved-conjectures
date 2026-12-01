import Green51TraceInverseDifferences
import Green51BinaryEllipticPointCount
import Green51KloostermanScaling

/-! # Kloosterman sums and monochromatic displacements -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51QuarticElliptic
open scoped BigOperators Classical

namespace Green51ReciprocalColours

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem balanced_sum {b : K} (nb : b≠0) : (∑ x : K,additive (b*x⁻¹))=0 := by
  calc _ = ∑ x : K,additive (b*x) := Equiv.sum_comp (Equiv.inv K) (fun x : K => additive (b*x))
       _ = 0 := by rw [orthogonal,if_neg nb]

theorem quadratic_weight {b : K} (nb : b≠0) :
    (∑ y : K,additive (b*(y^2+y)⁻¹))=1+kloosterman (1,b) := by
  classical
  have count := sum_by_value (fun y : K => y^2+y) (fun z => additive (b*z⁻¹))
  simp_rw [quadratic_fibre] at count
  rw [count]
  simp_rw [add_mul,one_mul]
  rw [sum_add_distrib,balanced_sum nb,zero_add,unit_split]
  have on_units (x : Kˣ) : additive (x:K)*additive (b*(x:K)⁻¹)=charPair (1,b) (point x) := by
    rw [←additive_sum]
    simp [charPair,point]
  simp only [inv_zero,mul_zero,additive,map_zero,sign_zero,mul_one,one_mul]
  exact congrArg (fun z : ℤ => 1+z) (sum_congr rfl (fun x _ => on_units x))

theorem row_kloosterman {c h : K} (nc : c≠0) (nh : h≠0) :
    rowSum c h=kloosterman (1,c/h)+2*additive (c/h)-1 := by
  rw [rescale c h nh,two_exceptions,quadratic_weight (div_ne_zero nc nh)]
  ring

end Green51ReciprocalColours

#print axioms Green51ReciprocalColours.balanced_sum
#print axioms Green51ReciprocalColours.quadratic_weight
#print axioms Green51ReciprocalColours.row_kloosterman
