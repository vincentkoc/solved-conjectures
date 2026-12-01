import Erdos722FixedOriginScalings

/-! Move the origin by a prescribed pure product with one edge of positive
cost. The pivot before and after that edge preserves the first point. -/
namespace Erdos722.PencilDistances
open CompositumPencils OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E F : Subfield K)
variable [Fintype E] [Fintype F]

theorem pure_move (x u a b : K) (hu : u≠0) (ha : a∈E) (hb : b∈F) :
    Within (design E∪design F) ∞ (finiteFrame x u) 1 (finiteFrame (x+u*(a*b)) u) := by
  by_cases nz : a*b=0
  · simpa only [nz,mul_zero,add_zero] using
      (Within.refl (D:=design E∪design F) (t:=∞) (f:=finiteFrame x u)).relax
  have prod : directionProduct E F (a*b) := ⟨a,ha,left_ne_zero_of_mul nz,b,hb,right_ne_zero_of_mul nz,rfl⟩
  have nd := mul_ne_zero hu nz
  have first := (pivot_product E F (y:=x) hu prod).append (shift_current E F nd)
  have last := pivot_product E F (y:=x+u*(a*b)) nd (product_inverse E F prod)
  simpa only [Nat.zero_add,Nat.add_zero,mul_assoc,mul_inv_cancel₀ nz,mul_one] using first.append last

theorem sum_move {n : ℕ} {z : K} (h : ProductSum E F n z) (x u : K) (hu : u≠0) :
    Within (design E∪design F) ∞ (finiteFrame x u) n (finiteFrame (x+u*z) u) := by
  induction h with
  | nil => simpa using (Within.refl (D:=design E∪design F) (t:=∞) (f:=finiteFrame x u))
  | add _ ha hb ih =>
    simpa only [mul_add,add_assoc] using ih.append (pure_move E F _ u _ _ hu ha hb)

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.pure_move
#print axioms Erdos722.PencilDistances.sum_move
