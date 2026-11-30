import Erdos478AlternatingDegreeCriterion
import Erdos478CosetFixedFactorialMoments

/-! Every normal observation kernel that still moves a root contains the
alternating root action. In particular this holds for smaller gap histories,
and for their solvable refinements at a certified prime length. -/
namespace Erdos478.PoissonGaps
open Equiv Function Finset Polynomial StoppedGaps PrimeLengthSieve BinaryGap FirstCollision FrobeniusCounts
  SolvableConditioning MulAction
open scoped Classical
noncomputable section
variable (K : Type) [Field K] [Algebra ℚ K] [Normal ℚ K]

theorem alternating_gap_kernel {k : ℕ} (prime : k.Prime) (five : 5≤k) (full : fullGapAction k)
    (sp : ((rationalGap k).map (algebraMap ℚ K)).Splits) (H : Subgroup (Aut K)) [H.Normal]
    (moves : ∀ x y : GapRoots K k, ∃ n : H,n.val • x=y) :
    alternatingGroup (GapRoots K k)≤H.map (toPermHom (Aut K) (GapRoots K k)) := by
  let F := rationalGap k
  let : Fact ((F.map (algebraMap ℚ K)).Splits) := ⟨sp⟩
  let ρ := Gal.galActionHom F K
  let π := Gal.restrict F K
  let τ := toPermHom (Aut K) (GapRoots K k)
  have eq (g : Aut K) : τ g = ρ (π g) := Perm.ext fun x => Subtype.ext (Gal.galActionHom_restrict F K g x).symm
  have ranges : τ.range=ρ.range := by
    ext a
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨π g,(eq g).symm⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨b,rfl⟩ := Gal.restrict_surjective F K g
      exact ⟨b,eq b⟩
  have sz := gap_card K prime sp
  let : Nontrivial (GapRoots K k) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [sz];omega)
  obtain ⟨x,y,ne⟩ := exists_pair_ne (GapRoots K k)
  obtain ⟨n,hn⟩ := moves x y
  apply alternating_of_normal_image τ H (by rw [Nat.card_eq_fintype_card,sz];exact five)
    (by rw [ranges];exact full K) n.property
  intro one
  have undo : n.val • x=x := congrArg (fun z : Perm (GapRoots K k) => z x) one
  exact ne (undo.symm.trans hn)

theorem alternating_lower_gaps (s : Finset ℕ) {k : ℕ} (prime : k.Prime) (five : 5≤k)
    (full : fullGapAction k) (small : ∀ i∈s,0 < i ∧ i < k)
    (sp : ∀ i∈insert k s,((rationalGap i).map (algebraMap ℚ K)).Splits) :
    alternatingGroup (GapRoots K k)≤(LowerKernel K s).map (toPermHom (Aut K) (GapRoots K k)) :=
  alternating_gap_kernel K prime five full (sp _ (mem_insert_self ..)) _ (lower_transitive K s prime small sp)

theorem alternating_conditioned_gaps {B : Type*} [Group B] [Group.IsSolvable B] (s : Finset ℕ)
    {k : ℕ} (prime : k.Prime) (five : 5≤k) (full : fullGapAction k) (ob : obstructed k)
    (small : ∀ i∈s,0 < i ∧ i < k) (sp : ∀ i∈insert k s,((rationalGap i).map (algebraMap ℚ K)).Splits)
    (χ : Aut K →* B) :
    alternatingGroup (GapRoots K k)≤(conditionedKernel K s χ).map (toPermHom (Aut K) (GapRoots K k)) := by
  apply alternating_gap_kernel K prime five full (sp _ (mem_insert_self ..))
  intro x y
  obtain ⟨n,hn,_⟩ := solvable_lower_pairs K s prime (by omega) ob small sp χ x x y y (by simp)
  exact ⟨n,hn⟩

#print axioms alternating_gap_kernel
#print axioms alternating_lower_gaps
#print axioms alternating_conditioned_gaps
end
end Erdos478.PoissonGaps
