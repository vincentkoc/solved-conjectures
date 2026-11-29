import Erdos478CoherentKeyFibres
import Erdos478BoundedKeyEnergy
import Erdos478SharedFamilyCharge

/-! # Distinct rational keys charge distinct ordered determinant comparisons -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients RisingOverlaps RisingOverlaps.RationalWindow
open scoped Classical
noncomputable section
variable {ι : Type*} {p ℓ v : ℕ}
abbrev Position (ℓ v p : ℕ) := Anchor ℓ v p × ℕ

def anchorPair (u w : ι → Position ℓ v p) (x : ι) := ((u x).1,(w x).1)
def rationalKey (u w : ι → Position ℓ v p) (x : ι) :=
  matchKey (u x).1 (w x).1 (u x).2 (w x).2
def comparison (u w : ι → Position ℓ v p) (z : ι × ι) :=
  (((u z.1).1.ordered (u z.1).2 (u z.2).2).forget,
   ((w z.1).1.ordered (w z.1).2 (w z.2).2).forget)

private theorem recover_sources [Fact p.Prime] {D : Finset ι} {u w : ι → Position ℓ v p}
    (inject : Set.InjOn u D) : Set.InjOn (comparison u w) (parallelPairs D (anchorPair u w)) := by
  rintro ⟨x,y⟩ m ⟨X,Y⟩ M eq
  obtain ⟨xy,col⟩ := mem_parallelPairs.mp m
  obtain ⟨XY,Col⟩ := mem_parallelPairs.mp M
  obtain ⟨mx,my,ne⟩ := mem_offDiag.mp xy
  obtain ⟨mX,mY,Ne⟩ := mem_offDiag.mp XY
  have a : (u x).1=(u y).1 := by exact congrArg (fun z : Anchor ℓ v p × Anchor ℓ v p => z.1) col
  have A : (u X).1=(u Y).1 := by exact congrArg (fun z : Anchor ℓ v p × Anchor ℓ v p => z.1) Col
  have diff : (u x).2≠(u y).2 := fun h => ne (inject mx my (Prod.ext a h))
  have Diff : (u X).2≠(u Y).2 := fun h => Ne (inject mX mY (Prod.ext A h))
  obtain ⟨base,i,j⟩ := Anchor.ordered_recover diff Diff (Label.forget_injective (congrArg Prod.fst eq))
  exact Prod.ext (inject mx mX (Prod.ext base i)) (inject my mY (Prod.ext (a.symm.trans (base.trans A)) j))

/-- Both scales are constant per anchor. Each marked entry supplies its matched factorial
and valid denominator and index bounds on both sides, without a shared valuation condition. -/
theorem determinant_charge [hp : Fact p.Prime] (D : Finset ι) (u w : ι → Position ℓ v p)
    (c e : Anchor ℓ v p → ZMod p) {Q H h : ℕ} (le : h≤H) (inject : Set.InjOn u D)
    (left : ∀ x∈D,(u x).1.q≤Q ∧ (u x).2≤h ∧ (u x).1.s+(u x).2<p ∧ c (u x).1≠0)
    (right : ∀ x∈D,(w x).1.q≤Q ∧ (w x).2≤h ∧ (w x).1.s+(w x).2<p)
    (matched : ∀ x∈D,valAt (u x).1 (c (u x).1) (u x).2=valAt (w x).1 (e (w x).1) (w x).2) :
    ((chargedPairs D (anchorPair u w) (rationalKey u w)).card:ℝ)≤(h:ℝ)^2*weightedScore 1 0 p Q H := by
  let T := chargedPairs D (anchorPair u w) (rationalKey u w)
  have inj : Set.InjOn (comparison u w) T := (recover_sources (w:=w) inject).mono (fun _ mz => (mem_charged.mp mz).1)
  have cert (z : ι × ι) (mz : z∈T) : comparison u w z∈pairs 1 0 Q H ∧
      p∣((comparison u w z).1.det (comparison u w z).2).natAbs ∧ radius (comparison u w z)≤h := by
    obtain ⟨⟨mx,my,_⟩,same⟩ := (mem_parallelPairs.mp (mem_charged.mp mz).1).imp_left mem_offDiag.mp
    have tag := (mem_charged.mp mz).2
    have a : (u z.2).1=(u z.1).1 := (congrArg (fun q : Anchor ℓ v p × Anchor ℓ v p => q.1) same).symm
    have b : (w z.2).1=(w z.1).1 := (congrArg (fun q : Anchor ℓ v p × Anchor ℓ v p => q.2) same).symm
    obtain ⟨qa,hi,vi,ca⟩ := left _ mx
    obtain ⟨_,hj,vj,_⟩ := left _ my
    obtain ⟨qb,hk,vk⟩ := right _ mx
    obtain ⟨_,hl,vl⟩ := right _ my
    have eq := matched _ my
    rw [a,b] at eq
    rw [a] at vj
    rw [b] at vl
    change matchKey _ _ _ _≠matchKey _ _ _ _ at tag
    rw [a,b] at tag
    have det : ((u z.1).1.ordered (u z.1).2 (u z.2).2).det
        ((w z.1).1.ordered (w z.1).2 (w z.2).2)≠0 := by
      intro zero
      apply tag
      apply (key_iff ..).mpr
      simpa only [Agree,ordered_rational] using Label.rational_iff_det.mpr zero
    refine ⟨mem_pairs.mpr ⟨(Label.forget_fits ..).mpr ((u z.1).1.ordered_fits qa (hi.trans le) (hj.trans le)),
      (Label.forget_fits ..).mpr ((w z.1).1.ordered_fits qb (hk.trans le) (hl.trans le)),?_⟩,
      Anchor.matched_divisor ca vi vj vk vl (matched _ mx) eq,?_⟩
    · simpa only [comparison,Label.det,Label.forget_num,Label.forget_den] using det
    · exact max_le ((Label.forget_span _).le.trans ((u z.1).1.ordered_span hi hj))
        ((Label.forget_span _).le.trans ((w z.1).1.ordered_span hk hl))
  exact charge_distinct T (comparison u w) hp.out inj
    (fun z m => (cert z m).1) (fun z m => (cert z m).2.1) (fun z m => (cert z m).2.2)

#print axioms determinant_charge
end
end Erdos478.WeightedOverlaps
