import Erdos478ProjectivePrimeDegreeCover
import Erdos478SolvableGapKernels
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The finite-group classification input is explicit. The kernel
inheritance uses only the checked simplicity of the alternating group. -/
namespace Erdos478.PoissonGaps
open Equiv Function Finset Polynomial StoppedGaps PrimeLengthSieve BinaryGap FirstCollision FrobeniusCounts
open scoped Classical
noncomputable section

/-- The nonaffine, nonexceptional branch of the classification of
transitive permutation groups of prime degree (Jones). -/
def primeDegreeClassification : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (k : ℕ) (_ : k.Prime) (_ : Fintype.card Y=k)
    (B : Subgroup (Perm Y)), (∀ x y : Y, ∃ b∈B,b x=y) →
    (∀ e : ZMod k ≃ Y,¬∀ g : B,∃ a b : ZMod k,∀ x,e.symm (g.val (e x))=a*x+b) →
    ¬exceptionalDegree k → B=alternatingGroup Y ∨ B=⊤

def fullGapAction (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Normal ℚ K] [Fact (((rationalGap k).map (algebraMap ℚ K)).Splits)],
  (Gal.galActionHom (rationalGap k) K).range=alternatingGroup (GapRoots K k) ∨
    (Gal.galActionHom (rationalGap k) K).range=⊤

theorem full_of_obstructed (classification : primeDegreeClassification) {k : ℕ} (prime : k.Prime)
    (exclude : ¬exceptionalDegree k) (ob : obstructed k) : fullGapAction k := by
  intro K _ _ _ split
  let : Fact k.Prime := ⟨prime⟩
  let F := rationalGap k
  let ρ := Gal.galActionHom F K
  have size := gap_card K prime split.out
  apply classification (F.rootSet K) k prime size ρ.range _ _ exclude
  · let : MulAction.IsPretransitive F.Gal (F.rootSet K) :=
      Gal.galAction_isPretransitive F (E:=K) (GapFamilies.irreducible_gap_rat prime.pos)
    intro x y
    obtain ⟨g,h⟩ := MulAction.exists_smul_eq F.Gal x y
    exact ⟨ρ g,⟨g,rfl⟩,h⟩
  · obtain ⟨σ,derange,power⟩ := ob
    let f := Gal.rootsEquivRoots F K
    have fixed (x : F.rootSet K) : ρ σ x≠x := by
      intro eq
      have transported : f (σ • f.symm x)=x := eq
      exact derange (f.symm x) (congrArg Subtype.val (f.injective
        (transported.trans (f.apply_symm_apply x).symm)))
    intro e all
    apply PrimeDifferences.nonaffine_of_derangement ρ (Gal.galActionHom_injective F K) fixed power e
    exact fun g => all (ρ.rangeRestrict g)

theorem alternating_of_normal_image {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y]
    (ρ : G →* Perm Y) (H : Subgroup G) [H.Normal] (five : 5≤Nat.card Y)
    (poss : ρ.range=alternatingGroup Y ∨ ρ.range=⊤) {g : G} (hg : g∈H) (moves : ρ g≠1) :
    alternatingGroup Y≤H.map ρ := by
  rcases poss with alt|full
  · let A := alternatingGroup Y
    let φ : G →* A := ρ.codRestrict A (fun g => show ρ g∈alternatingGroup Y from alt ▸ (show ρ g∈ρ.range from ⟨g,rfl⟩))
    have onto : Surjective φ := by
      intro a
      obtain ⟨g,hg⟩ := (show a.val∈ρ.range from alt.symm ▸ a.prop)
      exact ⟨g,Subtype.ext hg⟩
    let : (H.map φ).Normal := (inferInstance : H.Normal).map φ onto
    have top : H.map φ=⊤ := by
      rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top five (N:=H.map φ) with bot|top
      · have h : φ g∈H.map φ := ⟨g,hg,rfl⟩
        rw [bot,Subgroup.mem_bot] at h
        exact (moves (congrArg Subtype.val h)).elim
      · exact top
    intro a ha
    have h : (⟨a,ha⟩ : A)∈H.map φ := top ▸ Subgroup.mem_top _
    obtain ⟨u,hu,eq⟩ := h
    exact ⟨u,hu,congrArg Subtype.val eq⟩
  · let : (H.map ρ).Normal := (inferInstance : H.Normal).map ρ (MonoidHom.range_eq_top.mp full)
    apply Perm.alternatingGroup_le_of_normal five
    refine ⟨⟨⟨ρ g,⟨g,hg,rfl⟩⟩,1,?_⟩⟩
    intro h
    exact moves (congrArg Subtype.val h)

#print axioms primeDegreeClassification
#print axioms full_of_obstructed
#print axioms alternating_of_normal_image
end
end Erdos478.PoissonGaps
