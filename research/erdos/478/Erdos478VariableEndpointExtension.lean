import Erdos478PrecedingEndpointFields
import Erdos478ProjectiveResultantReduction

/-! Relative degrees with a variable cutoff for square-separated factorial-gap roots. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial IntermediateField LocalSpacing PolynomialErasures MultiplicativeErasures QuadraticPencils
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem preceding_degree_above {n : ℕ} (c : ℕ) (r k : Fin n → ℕ) (z : Fin n → K)
    (large : ∀ i,c<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (z i) (translatedGap ℚ (r i) (k i))=0) (i : Fin n) :
    c < (minpoly (precedingField z i) (z i)).natDegree := by
  let f : Fin (i.val+1) → Fin n := fun j => ⟨j.val,lt_of_lt_of_le j.isLt i.isLt⟩
  have bound := scaled_prefix c (fun j => k (f j)) (fun j => large _) (fun j l h => sep _ _ h)
  have rank := joined_endpoint_degree univ (fun j : Fin i.val => z (f j.castSucc))
    (fun j => r (f j.castSucc)) (fun j => k (f j.castSucc))
    (fun j _ => (Nat.zero_le c).trans_lt (large _)) (fun j _ => roots _)
  change Module.finrank ℚ (precedingField z i) ≤ ∏ j : Fin i.val,k (f j.castSucc) at rank
  change c*(∏ j : Fin i.val,k (f j.castSucc))<k i at bound
  have lower := relative_endpoint_degree ((Nat.zero_le c).trans_lt (large i)) (roots i) (precedingField z i)
  by_contra! small
  exact (Nat.mul_le_mul_left c rank |>.trans_lt bound).not_ge
    (lower.trans ((Nat.mul_le_mul_left _ small).trans_eq (Nat.mul_comm _ c)))

omit [FiniteDimensional ℚ K] in
theorem separated_endpoints_injective {n : ℕ} (r k : Fin n → ℕ) (z : Fin n → K)
    (positive : ∀ i,0<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (z i) (translatedGap ℚ (r i) (k i))=0) :
    Function.Injective z := by
  have degree (i) : (minpoly ℚ (z i)).natDegree=k i := by
    rw [←minpoly.eq_of_irreducible_of_monic (translated_irreducible _ (positive i))
      (roots i) (translated_degree ℚ _ (positive i)).monic]
    exact (translated_degree ℚ _ (positive i)).natDegree_eq
  have inc : StrictMono k := by
    intro i j lt
    have := sep i j lt
    nlinarith [positive i]
  intro i j eq
  exact inc.injective (by rw [←degree i,eq,degree j])

#print axioms preceding_degree_above
#print axioms separated_endpoints_injective
end
end Erdos478.ProjectiveErasures
