import CunninghamJonesOddFrobeniusGenerator

/-! Identify the permutation on the actual Jones roots by their unique
zero-constant representatives in open dyadic unit balls. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem square_centers {j : ℕ} (odd : Odd j) {z : Dyadic} (prim : IsPrimitiveRoot z j)
    {τ : Dyadic ≃ₐ[ℚ_[2]] Dyadic} (act : τ z=z^2) {x : Dyadic}
    (mem : x∈(finiteLocal 0 j).rootSet Dyadic) : τ x=x^2 := by
  let : NeZero j := ⟨odd.pos.ne'⟩
  rcases (zero_reference_roots odd.pos x).mp mem with rfl|⟨hx,_⟩
  · simp
  · obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one hx
    rw [map_pow,act,←pow_mul,←pow_mul,mul_comm]

theorem odd_root_permutation {m j : ℕ} (even : Even m) (odd : Odd j)
    {z : Dyadic} (prim : IsPrimitiveRoot z j) :
    ∃ f : (finiteLocal 0 j).rootSet Dyadic ≃ (finiteLocal m j).rootSet Dyadic,
      (∀ x, ‖x.val-(f x).val‖<1) ∧
      (∀ x y, ‖x.val-(f y).val‖<1 ↔ x=y) ∧
      ∀ τ : Dyadic ≃ₐ[ℚ_[2]] Dyadic, τ z=z^2 → ∀ x y, y.val=x.val^2 →
        τ (f x).val=(f y).val := by
  have mon : (finiteLocal m j).Monic := (finite_monic odd.pos).map _
  obtain ⟨f,near,apart⟩ := nearby_bijection mon (zero_reference_separable odd.pos)
    ((finiteLocal_degree m odd.pos).trans (finiteLocal_degree 0 odd.pos).symm)
    (fun _ hx _ hy => zero_reference_apart odd hx hy) (fun _ hx => even_shift_small even hx)
  refine ⟨f,near,?_,?_⟩
  · intro x y
    constructor
    · intro h
      by_contra ne
      have rev : ‖(f y).val-y.val‖<1 := by rw [norm_sub_rev];exact near y
      exact (not_lt_of_ge (zero_reference_apart odd x.property y.property (fun eq => ne (Subtype.ext eq)))) (close_trans h rev)
    · rintro rfl;exact near x
  · intro τ act x y sq
    have transport : ‖τ x.val-τ (f x).val‖<1 := by
      rw [←map_sub,←PadicAlgCl.spectralNorm_eq,←spectralNorm_eq_of_equiv]
      exact near x
    rw [square_centers odd prim act x.property,←sq,norm_sub_rev] at transport
    have root := Polynomial.rootSet_maps_to' (fun h => h) τ.toAlgHom (f x).property
    by_contra ne
    exact (not_lt_of_ge (apart _ root _ (f y).property ne)) (close_trans transport (near y))

theorem odd_jones_cyclotomic {t j : ℕ} (odd : Odd j) {z : Dyadic} (prim : IsPrimitiveRoot z j) :
    localSplitting (localJones t j)=ℚ_[2]⟮z⟯ ∧
      Module.finrank ℚ_[2] (localJones t j).SplittingField=orderOf (2:ZMod j) := by
  rw [←(finite_jones_maps t j).1]
  have even : Even (jonesConstant t) := ⟨(2^t+1)/3,by unfold jonesConstant;omega⟩
  exact ⟨even_odd_field even odd prim,odd_canonical_degree even odd⟩

#print axioms odd_root_permutation
#print axioms odd_jones_cyclotomic
end
end CunninghamChain.JonesFactorCounting.TameFields
