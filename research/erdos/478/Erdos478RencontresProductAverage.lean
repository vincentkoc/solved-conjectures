import Erdos478ExactRencontresFrequencies

/-! Product averages for fixed points of independent finite permutations. -/

namespace Erdos478.DiscriminantCharacters
open Finset Equiv FrobeniusCounts GapDensity LowGapAction FrobeniusCertificates
open scoped Classical
noncomputable section

theorem uniform_pi {I : Type*} [Fintype I] [DecidableEq I]
    (G : I → Type*) [∀ i, Fintype (G i)] (w : ∀ i, G i → ℝ) :
    uniform ((i : I) → G i) (fun g ↦ ∏ i, w i (g i)) = ∏ i, uniform (G i) (w i) := by
  simp only [uniform,LinearMap.coe_mk,AddHom.coe_mk,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

theorem all_indicator {I : Type*} [Fintype I] (P : I → Prop) :
    (if ∀ i, P i then (1:ℝ) else 0) = ∏ i, (if P i then 1 else 0) := by
  by_cases h : ∀ i, P i
  · simp [h]
  · simp only [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem permutation_atom (k b : ℕ) (hb : b ≤ k) :
    uniform (Perm (Fin k)) (fun g ↦ if pointCount g=b then (1:ℝ) else 0) =
      ((k.choose b*numDerangements (k-b):ℕ):ℝ)/k.factorial := by
  simp only [uniform,LinearMap.coe_mk,AddHom.coe_mk,sum_boole,Fintype.card_perm,Fintype.card_fin]
  rw [count_exact k b hb]

#print axioms uniform_pi
#print axioms all_indicator
#print axioms permutation_atom
end
end Erdos478.DiscriminantCharacters
