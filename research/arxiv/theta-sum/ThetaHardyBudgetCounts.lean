import ThetaHardySignedTailApproximation
import ThetaHardySignedTailMesh
import ThetaDiagonalConstant

/-! Odd hyperbola cutoffs are encoded without ambiguity by the cardinality of their primitive row labels. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBudgetCounts
open ThetaHardyExtremeCutoff (labels extreme eligible)
open ThetaHardySignedTailMesh (axisWeight)
open ThetaDiagonalConstant (diagonalConstant)

def height (j : ℕ) := 2*j+1
def size (j : ℕ) := (labels (height j)).card

lemma included {h k : ℕ} (le : h≤k) : labels h⊆labels k := by
  rintro ⟨u,b⟩ z
  obtain ⟨hu,hb,ou,ob,c,ub⟩ := ThetaPrimitiveHardyInjection.spec.mp z
  exact ThetaPrimitiveHardyInjection.spec.mpr ⟨⟨hu.1,hu.2.trans le⟩,⟨hb.1,hb.2.trans le⟩,ou,ob,c,ub.trans le⟩

lemma axis (j : ℕ) : (height j,1)∈labels (height j) := by
  apply ThetaPrimitiveHardyInjection.spec.mpr
  simp [height,Nat.add_mod]

theorem strict : StrictMono size := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨included (by unfold height;omega),?_⟩
  intro same
  have old := same ▸ (axis (j+1))
  have ub := (ThetaPrimitiveHardyInjection.spec.mp old).1.2
  unfold height at ub
  omega

lemma positive (j : ℕ) : 0< size j := card_pos.mpr ⟨_,axis j⟩

def correction (k : ℕ) : ℝ :=
  if k=0 then 0 else diagonalConstant-axisWeight (height (Function.invFun size k))

lemma decodes (j : ℕ) : correction (size j)=diagonalConstant-axisWeight (height j) := by
  rw [correction,if_neg (positive j).ne',Function.leftInverse_invFun strict.injective]

lemma grows : Tendsto height atTop atTop := tendsto_atTop.mpr (fun b =>
  (eventually_ge_atTop b).mono (fun j le => by unfold height;omega))

theorem cardinal {p h : ℕ} [Fact p.Prime] (odd : p%2=1) (ok : eligible p h) (lt : h<p) (cap : 2*h^2<p) :
    (extreme p h).card=(labels h).card := by
  rw [ThetaHardyExtremeCutoff.exact_set odd ok,card_image_of_injOn (ThetaPrimitiveHardyInjection.injective_of_small lt cap)]

end Arxiv.«2501.03234».ThetaHardyBudgetCounts
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetCounts.strict
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetCounts.decodes
