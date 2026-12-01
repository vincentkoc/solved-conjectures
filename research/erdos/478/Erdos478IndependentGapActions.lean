import Erdos478VandermondeCharacterSquare
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Group.Int.Units

/-! Joint signs from nontrivial products of quadratic characters. -/

namespace Erdos478.DiscriminantCharacters
open Finset

private theorem product_values {ι : Type*} (S : Finset ι) (f : ι → ℤˣ) :
    (∏ i ∈ S, (f i : ℤ)) = ((∏ i ∈ S, f i : ℤˣ) : ℤ) := (map_prod (Units.coeHom ℤ) f S).symm

variable {I G : Type*} [Fintype I] [Group G] [Fintype G]

private theorem character_sum_zero (χ : G →* ℤˣ) (h : ∃ a, χ a ≠ 1) :
    (∑ g : G, (χ g : ℤ)) = 0 := by
  obtain ⟨a,h⟩ := h
  have ha : χ a = -1 := (Int.units_eq_one_or (χ a)).resolve_left h
  have eqn := Equiv.sum_comp (Equiv.mulLeft a) (fun g ↦ (χ g : ℤ))
  simp only [Equiv.coe_mulLeft,map_mul,ha,Units.val_neg,
    neg_one_mul,sum_neg_distrib] at eqn
  omega

/-- If every nonempty product of signs takes value minus one somewhere, every
prescribed vector of signs is attained simultaneously. -/
theorem signs_surjective (χ : I → G →* ℤˣ)
    (detect : ∀ S : Finset I, S.Nonempty → ∃ g : G, ∏ i ∈ S, χ i g ≠ 1) (y : I → ℤˣ) :
    ∃ g : G, ∀ i, χ i g = y i := by
  classical
  let W (g : G) : ℤ := ∏ i, (1+(y i : ℤ)*(χ i g : ℤ))
  have identity : ∑ g, W g = (Fintype.card G : ℤ) := by
    simp only [W,prod_one_add]
    rw [sum_comm,sum_eq_single ∅]
    · simp
    · intro S _ hn
      let ψ : G →* ℤˣ := ∏ i ∈ S, χ i
      have hψ (g : G) : ψ g = ∏ i ∈ S, χ i g := MonoidHom.finsetProd_apply _ _ _
      have hz := character_sum_zero ψ (by simpa only [hψ] using detect S (nonempty_iff_ne_empty.mpr hn))
      simp_rw [prod_mul_distrib,product_values,←hψ]
      rw [←mul_sum,hz,mul_zero]
    · simp
  by_contra! hn
  have wz (g : G) : W g = 0 := by
    obtain ⟨i,hi⟩ := hn g
    apply prod_eq_zero (mem_univ i)
    rcases Int.units_eq_one_or (χ i g) with hp|hp <;>
      rcases Int.units_eq_one_or (y i) with hq|hq <;> simp_all
  simp only [wz,sum_const_zero] at identity
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) identity.symm

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

omit [Fintype I] in
/-- If a product of rational radicands is nonsquare, a Galois automorphism
moves the product of the chosen square roots. -/
theorem detects_square (δ : I → ℚ) (v : I → K) (sq : ∀ i, (v i)^2 = algebraMap ℚ K (δ i))
    (χ : I → (K ≃ₐ[ℚ] K) →* ℤˣ) (action : ∀ g i, g (v i) = (χ i g : ℤ)*v i)
    (S : Finset I) (nonsquare : ¬IsSquare (∏ i ∈ S, δ i)) :
    ∃ g : K ≃ₐ[ℚ] K, ∏ i ∈ S, χ i g ≠ 1 := by
  classical
  by_contra! h
  have fix (g : K ≃ₐ[ℚ] K) : g (∏ i ∈ S, v i) = ∏ i ∈ S, v i := by
    rw [map_prod]
    simp_rw [action,prod_mul_distrib,←Int.cast_prod,product_values,h]
    simp
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) _).mpr fix
  apply nonsquare
  refine ⟨x, (algebraMap ℚ K).injective ?_⟩
  rw [map_prod,map_mul,hx,←pow_two,←prod_pow]
  exact prod_congr rfl fun i _ ↦ (sq i).symm

#print axioms detects_square
#print axioms signs_surjective
end Erdos478.DiscriminantCharacters
