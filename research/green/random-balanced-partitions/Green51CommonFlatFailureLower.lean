import Green51ExcludedDirectionProbability
import Green51ObstructionToEveryFlat
import Green51PermutationEventFractions

/-! # Lower bounds for failing to cover every eligible affine flat -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularBlockers
open scoped Classical Pointwise
namespace Green51PartitionFailure

noncomputable def failure_fraction {n L : ℕ} (A : Finset (Cube n)) (C : Fin L → Finset A) (b t : ℕ) : ℝ :=
  perm_fraction A (fun g => ¬joint (fun i => relabel_cell A g (C i)) b t)

theorem failure_lower {n L b : ℕ} (rank : b < n) (A : Finset (Cube n)) (hk : 0 < A.card)
    (C : Fin L → Finset A) (i : Fin L) (t : ℕ)
    (small : 2*((cost n b+1)*(C i).card) ≤ A.card) :
    exp (-2*(cost n b+1:ℝ)*((C i).card:ℝ)^2/A.card) ≤ failure_fraction A C b t := by
  obtain ⟨T,nz,budget,hit⟩ := flat_blocker rank
  let R := fun B : Finset (Cube n) => Disjoint (B+B) T
  have good := avoid_exp A T nz (m:=(C i).card) hk ((show 2*((T.card+1)*(C i).card) ≤
    2*((cost n b+1)*(C i).card) by gcongr).trans small)
  have same : avoiding A T (C i).card = @Finset.filter _ R (fun B => Classical.propDecidable (R B)) (A.powersetCard (C i).card) := by
    ext B
    simp [avoiding,R]
  calc exp (-2*(cost n b+1:ℝ)*((C i).card:ℝ)^2/A.card) ≤
        exp (-2*(T.card+1:ℝ)*((C i).card:ℝ)^2/A.card) := by
          apply exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have cap : (T.card:ℝ) ≤ cost n b := by exact_mod_cast budget
          linarith
       _ ≤ (avoiding A T (C i).card).card/(A.card.choose (C i).card:ℝ) := good
       _ = perm_fraction A (fun g => R (relabel_cell A g (C i))) := by rw [same];exact (fraction_cell A (C i) R).symm
       _ ≤ failure_fraction A C b t := fraction_mono A (fun g h => flat_failure hit _ i h)

end Green51PartitionFailure

#print axioms Green51PartitionFailure.failure_fraction
#print axioms Green51PartitionFailure.failure_lower
