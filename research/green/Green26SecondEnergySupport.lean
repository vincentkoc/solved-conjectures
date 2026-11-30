import Green26MixedCubeEnergy

/-! # Equality in the row-cut energy bound permits only one extra entry -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26SubspaceMassGap
  Green26TernarySupportMatching Green26RowCutWeights Green26MixedCubeEnergy
open scoped Classical

namespace Green26SecondEnergySupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matching with exactly one nonzero coefficient outside it. -/
def OneExtra (L : Frame ι) : Prop :=
  ∃ (σ : Equiv.Perm ι) (i j : ι), Matches L σ ∧ i ≠ j ∧ entry L i (σ j) ≠ 0 ∧
    ∀ a b, a ≠ b → entry L a (σ b) ≠ 0 → a = i ∧ b = j

omit [Fintype ι] in
theorem separate {i j a b : ι} (hab : a ≠ b) (hd : ¬(a = i ∧ b = j)) :
    ∃ T : Finset ι, a ∈ T ∧ b ∉ T ∧ ¬(i ∈ T ∧ j ∉ T) := by
  by_cases h : a = i
  · have hbj : b ≠ j := fun e => hd ⟨h,e⟩
    exact ⟨{a,j}, by simp,by simp [hab.symm,hbj],by simp⟩
  · exact ⟨{a},by simp,by simp [hab.symm],by simp [Ne.symm h]⟩

theorem rigid (L : Frame ι) (hn : ¬ Monomial L)
    (heq : 18 * energy L = 17 * 6 ^ Fintype.card ι) : OneExtra L := by
  classical
  obtain ⟨σ,hσ⟩ := exists_matching L
  obtain ⟨i,j,hij,hij'⟩ := extra hσ hn
  refine ⟨σ,i,j,hσ,hij,hij',?_⟩
  intro a b hab he
  by_contra hd
  obtain ⟨T,hTa,hTb,hTs⟩ := separate hab hd
  have hnT := crossing hσ he hTa hTb
  have hgap := (bound (kernel L T)).2 hnT
  have hcT : capacity (kernel L T) = load T := cap L T
  rw [hcT] at hgap
  have hp : 0 < load T := by unfold load; positivity
  have hs : 4 * mass (kernel L T) + (if i ∈ T ∧ j ∉ T then load T else 0) <
      4 * load T := by rw [if_neg hTs]; omega
  have hsum := sum_lt_sum (s := univ) (fun U _ => cut_budget L σ hσ i j hij' U)
    ⟨T,mem_univ _,hs⟩
  simp only [sum_add_distrib,← mul_sum,← Green26MixedCubeEnergy.expansion,
    Green26RowCutWeights.total] at hsum
  have hc := Green26RowCutWeights.cut i j hij
  omega

end Green26SecondEnergySupport

#print axioms Green26SecondEnergySupport.separate
#print axioms Green26SecondEnergySupport.rigid
