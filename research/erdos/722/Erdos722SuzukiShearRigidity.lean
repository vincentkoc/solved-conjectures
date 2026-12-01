import Erdos722ClassicalShearRigidity

/-! An ordinary Suzuki–Tits circle recovers the scaling from its vertical
shifts and the shear from the coefficient of the highest remaining power. -/
namespace Erdos722.InversivePacking
open Finset Polynomial OvoidSections
open scoped Polynomial Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem twisted_rigid (k : ℕ) (degree : 2 < 2^k)
    (sq : ∀ x : K,iterateFrobenius K 2 k (iterateFrobenius K 2 k x)=x^2)
    {s t : Kˣ} {u v : K} {B : Finset (Label K)} (bf : none∉B)
    (large : 2*2^k<B.card) (first : circle (pulled (titsNorm (iterateFrobenius K 2 k)) s u) B)
    (second : circle (pulled (titsNorm (iterateFrobenius K 2 k)) t v) B) : s=t ∧ u=v := by
  let θ := iterateFrobenius K 2 k
  obtain ⟨a,b,c,old⟩ := normalized_twisted θ s u first bf
  obtain ⟨d,e,f,new⟩ := normalized_twisted θ t v second bf
  have cnt := count_columns bf _ _ (fun x y hit ↦ twist_quadratic θ sq ((old x y).mp hit))
  have enough : 2^k<(columns B).card := by omega
  have onrow (x : K) (hx : x∈columns B) :
      (s:K)/θ (s:K)*x+b=(t:K)/θ (t:K)*x+e ∧
      (x^2*θ x+u*x^2+θ u*θ x)/θ (s:K)+a*x+c=(x^2*θ x+v*x^2+θ v*θ x)/θ (t:K)+d*x+f := by
    obtain ⟨y,hy⟩ := (mem_columns x).mp hx
    exact same_row θ (twist_eigen θ sq) ((old x y).mp hy) (fun z ↦ (old x z).symm.trans (new x z))
  obtain ⟨ratio,_⟩ := affine_coefficients (by omega : 1<(columns B).card) (fun x h ↦ (onrow x h).1)
  have st := twist_ratio_injective θ sq s t ratio
  subst t
  have nz : θ (s:K)≠0 := (map_ne_zero θ).mpr s.ne_zero
  let P : K[X] := C (u-v)*X^2+(C ((a-d)*θ (s:K))*X+C ((c-f)*θ (s:K)))
  have low : P.natDegree≤2 := natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (by simp)) ((affine_poly_degree _ _).trans (by decide))
  have vanish (x : K) (hx : x∈columns B) : (θ u-θ v)*x^(2^k)+P.eval x=0 := by
    have h := (onrow x hx).2
    field_simp at h
    simp only [P,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    change (θ u-θ v)*θ x+_=0
    linear_combination h
  exact ⟨rfl,θ.injective (sub_eq_zero.mp (leading_vanish enough _ P (low.trans_lt degree) vanish))⟩

#print axioms twisted_rigid
end Erdos722.InversivePacking
