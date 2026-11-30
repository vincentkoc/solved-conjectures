import Erdos478SolvableRootRefinements
import Erdos478CertifiedLowerKernel

/-! The earlier gap observations can be combined with the full value of any
solvable Galois quotient. The quotient size need not be prime to the new length. -/
namespace Erdos478.SolvableConditioning
open Polynomial Equiv Finset BinaryGap FirstCollision FrobeniusCounts StoppedGaps
noncomputable section
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]
variable {B : Type*} [Group B] [Group.IsSolvable B]

abbrev conditionedKernel (s : Finset ℕ) (χ : Aut K →* B) :=
  (lowerAction K s).ker ⊓ χ.ker

theorem solvable_lower_pairs (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (three : 2<l)
    (ob : obstructed l) (small : ∀ k∈s,0<k ∧ k<l)
    (split : ∀ k∈insert l s,((rationalGap k).map (algebraMap ℚ K)).Splits)
    (χ : Aut K →* B) (a b c d : GapRoots K l) (pat : a=b ↔ c=d) :
    ∃ n : conditionedKernel K s χ,n.val • a=c ∧ n.val • b=d := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  let F := rationalGap l
  let : Fact ((F.map (algebraMap ℚ K)).Splits) := ⟨split _ (mem_insert_self ..)⟩
  let ρ := Gal.galActionHom F K
  let π := Gal.restrict F K
  have bridge (g : Aut K) (x : GapRoots K l) : ρ (π g) x=g • x :=
    Subtype.ext (Gal.galActionHom_restrict F K g x)
  have before : paired (ρ.comp π) (lowerAction K s).ker := by
    intro x y v w eqv
    obtain ⟨n,hx,hy⟩ := obstructed_lower_pairs K s hl ob small split x y v w eqv
    exact ⟨n.val,n.property,(bridge n.val x).trans hx,(bridge n.val y).trans hy⟩
  have size : Fintype.card (F.rootSet K)=l := gap_card K hl (split _ (mem_insert_self ..))
  obtain ⟨σ,derange,power⟩ := ob
  let e := Gal.rootsEquivRoots F K
  have fixed (x : F.rootSet K) : ρ σ x ≠ x := by
    intro eq
    have transported : e (σ • e.symm x) = x := eq
    exact derange (e.symm x) (congrArg Subtype.val (e.injective
      (transported.trans (e.apply_symm_apply x).symm)))
  have faith := Gal.galActionHom_injective F K
  obtain ⟨g,hg,hx,hy⟩ := paired_solvable_kernel π (Gal.restrict_surjective F K) ρ faith size
    three (PrimeDifferences.nonaffine_of_derangement ρ faith fixed power)
    (lowerAction K s).ker before χ a b c d pat
  exact ⟨⟨g,hg⟩,(bridge g a).symm.trans hx,(bridge g b).symm.trans hy⟩

#print axioms conditionedKernel
#print axioms solvable_lower_pairs
end
end Erdos478.SolvableConditioning
