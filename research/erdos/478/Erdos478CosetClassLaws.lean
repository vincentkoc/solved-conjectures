import Erdos478ParityProductFormula
import Erdos478ProgressionSignQuotient

/-! Exact sign quotients and their product laws for all side classes at once. -/
namespace Erdos478.ParityResolved
open Equiv Finset FrobeniusCounts Function DiscriminantCharacters LowGapAction QuotientGroup
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {k : I → ℕ}
variable {G B : Type*} [Group G] [Fintype G] [Group B] [Group.IsSolvable B]
variable (ρ : G →* ((i : I) → Perm (Fin (k i)))) (χ : G →* B)

omit [Fintype I] in
theorem signature_onto (two : ∀ i,2≤k i) : Surjective (signature (fun i ↦ Fin (k i))) := by
  let (i : I) : Nontrivial (Fin (k i)) := Fin.nontrivial_iff_two_le.mpr (two i)
  intro s
  choose π h using fun i ↦ Perm.sign_surjective (Fin (k i)) (s i)
  exact ⟨π,funext h⟩

theorem parityMean_coset (W : Subgroup (I → ℤˣ)) (z z' : I → ℤˣ)
    (h : (z : (I → ℤˣ) ⧸ W)=z') (w : ((i : I) → Perm (Fin (k i))) → ℝ) :
    parityMean W z w=parityMean W z' w := by
  have cond (t : I → ℤˣ) : t*z⁻¹∈W ↔ t*z'⁻¹∈W := by
    simp only [←div_eq_mul_inv,←QuotientGroup.eq_iff_div_mem,h]
  let e : signCoset W z ≃ signCoset W z' := Equiv.subtypeEquivRight cond
  exact uniform_equivalence e (fun t ↦ uniform (signRows (fun i ↦ Fin (k i)) t.val)
    (fun π ↦ w (fun i ↦ (π i).val)))

theorem side_class_laws (onto : Surjective ρ) (sur : Surjective χ) (five : ∀ i,5≤k i) :
    ∃ W : Subgroup (I → ℤˣ), ∃ ψ : B →* (I → ℤˣ) ⧸ W, Surjective ψ ∧
      ∀ (a : B) (z : I → ℤˣ), (z : (I → ℤˣ) ⧸ W)=ψ a →
      ∀ w : ((i : I) → Perm (Fin (k i))) → ℝ,
        uniform G (fun g ↦ if χ g=a then w (ρ g) else 0)/
          uniform G (fun g ↦ if χ g=a then 1 else 0)=parityMean W z w := by
  let f := (signature (fun i ↦ Fin (k i))).comp ρ
  let W := allowedSignSubgroup ρ χ
  let ψ : B →* (I → ℤˣ) ⧸ W := sideQuotient χ sur f
  refine ⟨W,ψ,sideQuotient_onto χ sur f ((signature_onto (fun i ↦ (by decide : 2≤5).trans (five i))).comp onto),?_⟩
  intro a z hz w
  obtain ⟨u,rfl⟩ := sur a
  have eq : (f u : (I → ℤˣ) ⧸ W)=z := (sideQuotient_apply χ sur f u).symm.trans hz.symm
  exact (permutation_mixture ρ χ onto five u w).trans (parityMean_coset W (f u) z eq w)

#print axioms signature_onto
#print axioms parityMean_coset
#print axioms side_class_laws
end
end Erdos478.ParityResolved
