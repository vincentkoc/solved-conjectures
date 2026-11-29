import Green51MissingSubspaceCounts
import Mathlib.Algebra.Polynomial.Coeff

/-! # Independence polynomials of missing-direction graphs -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Polynomial Classical
variable {I G W U : Type*} [AddCommGroup G] [AddCommGroup W] [AddCommGroup U]

def weight {X : Type*} [Fintype X] (f : X → Bool) : ℕ :=
  ∑ x, if f x then 1 else 0

noncomputable def enumerator [Fintype I] [Fintype G] (a : I → G) : ℕ[X] :=
  ∑ f : Masks a, X ^ weight f.val

theorem chart_weight [Fintype G] [Fintype W] [Fintype U]
    (a : I → U) (e : G ≃+ W × U) (b : I → G) (base : ∀ i, e (b i)=(0,a i))
    (f : Masks b) :
    weight f.val = ∑ w, weight ((chart_masks a e b base f w).val) := by
  classical
  calc
    weight f.val = ∑ x : W × U, if f.val (e.symm x) then 1 else 0 :=
      (e.symm.toEquiv.sum_comp (fun x => if f.val x then (1:ℕ) else 0)).symm
    _ = _ := Fintype.sum_prod_type _

theorem chart_polynomial [Fintype I] [Fintype G] [Fintype W] [Fintype U]
    (a : I → U) (e : G ≃+ W × U) (b : I → G) (base : ∀ i, e (b i)=(0,a i)) :
    enumerator b = enumerator a ^ Fintype.card W := by
  classical
  let ex := chart_masks a e b base
  calc
    enumerator b = ∑ f : Masks b, ∏ w, (X : ℕ[X]) ^ weight (ex f w).val := by
      unfold enumerator
      apply sum_congr rfl
      intro f _
      rw [chart_weight a e b base f, Finset.prod_pow_eq_pow_sum]
    _ = ∑ r : W → Masks a, ∏ w, (X : ℕ[X]) ^ weight (r w).val :=
      ex.sum_comp (fun r : W → Masks a => ∏ w, (X : ℕ[X]) ^ weight (r w).val)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : W) (t : Masks a) => (X : ℕ[X]) ^ weight t.val)]
      simp [enumerator]

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.weight
#print axioms Green51DirectionProfiles.enumerator
#print axioms Green51DirectionProfiles.chart_weight
#print axioms Green51DirectionProfiles.chart_polynomial
