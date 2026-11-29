import Erdos722SupportedOverlapTail
import Erdos722DirectedOverlapPacking
import Erdos722SeparatedRefinementFamilies

/-! Simultaneous upper separation and a lower overlap for every ordered pair and point permutation. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def supportMean (T : Finset (Finset V)) : ℝ := (M.pool∩T).card/((m-t).choose (k-t):ℝ)

def LowerSupported (δ : ℝ) (F : Finset (Finset (Finset V))) : Prop :=
  ∀ H∈F,∀ K∈F,H≠K → ∀ g : Perm V,
    M.supportMean (relabel g K)-δ<((H∩relabel g K).card:ℝ)

private def low (δ : ℝ) (T : Finset (Finset V)) : Finset M.Word := by
  classical
  exact univ.filter fun w => ((M.blocks w∩T).card:ℝ)≤M.supportMean T-δ

theorem two_sided_family {θ δ U L : ℝ} (one : θ≤1)
    (upper : ∀ w : M.Word,((M.orbitBall θ w).card:ℝ)≤U)
    (lower : ∀ w : M.Word,∀ g : Perm V,∀ W : Finset M.Word,
      (∀ u∈W,((M.blocks u∩relabel g (M.blocks w)).card:ℝ)≤M.supportMean (relabel g (M.blocks w))-δ) →
        (W.card:ℝ)≤L) :
    ∃ F,M.Separated θ F ∧ M.LowerSupported δ F ∧
      (Fintype.card M.Word:ℝ)≤F.card*(2*(U+(Fintype.card V).factorial*L)) := by
  classical
  let missed (w : M.Word) := (univ : Finset (Perm V)).biUnion fun g => M.low δ (relabel g (M.blocks w))
  let bad (w : M.Word) := M.orbitBall θ w ∪ missed w
  have isSelf (w : M.Word) : w∈M.orbitBall θ w := by
    apply (M.mem_ball θ w w).mpr
    refine ⟨Equiv.refl _,?_⟩
    have same : relabel (Equiv.refl V) (M.blocks w)=M.blocks w := by ext B;simp [relabel]
    rw [same,inter_self,M.size,Nat.cast_mul]
    exact mul_le_of_le_one_left (by positivity) one
  have cap (w : M.Word) : ((bad w).card:ℝ)≤U+(Fintype.card V).factorial*L := by
    have lc (g : Perm V) (_ : g∈univ) : ((M.low δ (relabel g (M.blocks w))).card:ℝ)≤L :=
      lower w g _ (fun u hu => (mem_filter.mp hu).2)
    have sumcap := sum_le_sum lc
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm] at sumcap
    have cost : ((missed w).card:ℝ)≤∑ g : Perm V,((M.low δ (relabel g (M.blocks w))).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=(univ:Finset (Perm V))) (t:=fun g => M.low δ (relabel g (M.blocks w))))
    exact (show ((bad w).card:ℝ)≤((M.orbitBall θ w).card:ℝ)+(missed w).card by exact_mod_cast card_union_le ..).trans
      (add_le_add (upper w) (cost.trans sumcap))
  obtain ⟨W,_,apart,budget⟩ := directed_selection bad (fun w => mem_union_left _ (isSelf w)) cap univ
  have high {u w} (hu : u∈W) (hw : w∈W) (ne : u≠w) := fun h => apart u hu w hw ne (mem_union_left _ h)
  have inj : Set.InjOn M.blocks W := by
    intro u hu w hw eq
    by_contra ne
    apply high hu hw ne
    apply (M.mem_ball θ u w).mpr
    simpa only [eq] using (M.mem_ball θ w w).mp (isSelf w)
  refine ⟨W.image M.blocks,⟨?_,?_⟩,?_,?_⟩
  · rintro H hH
    obtain ⟨w,_,rfl⟩ := mem_image.mp hH
    exact ⟨M.ordinary w,⟨w,rfl⟩⟩
  · rintro H hH K hK ne g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hH
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hK
    exact lt_of_not_ge fun le => high hu hw (fun e => ne (congrArg M.blocks e)) ((M.mem_ball θ u w).mpr ⟨g,le⟩)
  · rintro H hH K hK ne g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hH
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hK
    apply lt_of_not_ge
    intro h
    apply apart u hu w hw (fun e => ne (congrArg M.blocks e))
    apply mem_union_right
    exact mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · simpa only [card_image_of_injOn inj,card_univ] using budget

#print axioms supportMean
#print axioms LowerSupported
#print axioms two_sided_family
end
end Erdos722.BlockRefinements.Model