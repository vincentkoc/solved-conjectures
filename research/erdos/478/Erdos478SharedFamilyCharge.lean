import Erdos478ParallelImageFibres
import Erdos478MatchedAnchorDivisors

/-! # One shared determinant charge for all collisions in a rescaled family -/
namespace Erdos478.AnchorQuotients.Anchor
open Finset Real
open scoped Classical
noncomputable section
variable {ℓ v p : ℕ}
abbrev Slot (ℓ v p : ℕ) := Anchor ℓ v p × ℕ

def entry (c : Anchor ℓ v p → ZMod p) (x : Slot ℓ v p) := c x.1*(x.1.s+x.2).factorial

private def cell (r : Slot ℓ v p → Slot ℓ v p) (x : Slot ℓ v p) := (x.1,(r x).1)
private def comparison (r : Slot ℓ v p → Slot ℓ v p) (z : Slot ℓ v p × Slot ℓ v p) :=
  ((z.1.1.ordered z.1.2 z.2.2).forget,((r z.1).1.ordered (r z.1).2 (r z.2).2).forget)

private theorem comparison_inj [Fact p.Prime] (D : Finset (Slot ℓ v p)) (r : Slot ℓ v p → Slot ℓ v p) :
    Set.InjOn (comparison r) (parallelPairs D (cell r)) := by
  rintro ⟨⟨a,i⟩,b,j⟩ m ⟨⟨a',i'⟩,b',j'⟩ m' eq
  obtain ⟨m,color⟩ := mem_parallelPairs.mp m
  obtain ⟨m',color'⟩ := mem_parallelPairs.mp m'
  have ab : a=b := congrArg Prod.fst color
  have ab' : a'=b' := congrArg Prod.fst color'
  subst b
  subst b'
  have ne : i≠j := fun h => (mem_offDiag.mp m).2.2 (by simp [h])
  have ne' : i'≠j' := fun h => (mem_offDiag.mp m').2.2 (by simp [h])
  have left : a.ordered i j=a'.ordered i' j' := Label.forget_injective (congrArg Prod.fst eq)
  obtain ⟨rfl,rfl,rfl⟩ := ordered_recover ne ne' left
  rfl

private theorem comparison_spec [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p))
    (c : Anchor ℓ v p → ZMod p) {Q H h : ℕ} (le : h≤H)
    (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p ∧ c a≠0) (D : Finset (Slot ℓ v p)) (r : Slot ℓ v p → Slot ℓ v p)
    (inside : D⊆S ×ˢ range (h+1)) (represent : ∀ z∈D,r z∈S ×ˢ range (h+1) ∧ r z≠z ∧ entry c (r z)=entry c z)
    (z : Slot ℓ v p × Slot ℓ v p) (mz : z∈parallelPairs D (cell r)) :
    comparison r z∈pairs 1 0 Q H ∧ p∣((comparison r z).1.det (comparison r z).2).natAbs ∧ radius (comparison r z)≤h := by
  rcases z with ⟨⟨a,i⟩,b,j⟩
  obtain ⟨m,color⟩ := mem_parallelPairs.mp mz
  have ab : a=b := congrArg Prod.fst color
  subst b
  obtain ⟨mi,mj,diff⟩ := mem_offDiag.mp m
  have ij : i≠j := fun e => diff (by simp [e])
  obtain ⟨ai,hi⟩ := mem_product.mp (inside mi)
  have hj := (mem_product.mp (inside mj)).2
  obtain ⟨qa,va,ca⟩ := valid a ai
  obtain ⟨ri,ni,ei⟩ := represent _ mi
  obtain ⟨rj,_,ej⟩ := represent _ mj
  obtain ⟨⟨b,k⟩,rk⟩ := (show ∃ z, r (a,i)=z from ⟨_,rfl⟩)
  obtain ⟨⟨b',l⟩,rl⟩ := (show ∃ z, r (a,j)=z from ⟨_,rfl⟩)
  have same : b=b' := by simpa only [cell,rk,rl] using congrArg Prod.snd color
  subst b'
  rw [rk] at ri ni ei
  rw [rl] at rj ej
  obtain ⟨bk,hk⟩ := mem_product.mp ri
  have hl := (mem_product.mp rj).2
  obtain ⟨qb,vb,_⟩ := valid b bk
  have i0 : i≤h := Nat.le_of_lt_succ (mem_range.mp hi)
  have j0 : j≤h := Nat.le_of_lt_succ (mem_range.mp hj)
  have k0 : k≤h := Nat.le_of_lt_succ (mem_range.mp hk)
  have l0 : l≤h := Nat.le_of_lt_succ (mem_range.mp hl)
  change c b*(b.s+k).factorial=c a*(a.s+i).factorial at ei
  change c b*(b.s+l).factorial=c a*(a.s+j).factorial at ej
  have apart : a≠b ∨ c a≠c b ∨ i≠k ∨ j≠l := by
    by_cases e : a=b
    · exact Or.inr (Or.inr (Or.inl fun eq => ni (Prod.ext e.symm eq.symm)))
    · exact Or.inl e
  simp only [comparison,rk,rl]
  refine ⟨mem_pairs.mpr ⟨(Label.forget_fits ..).mpr (a.ordered_fits qa (i0.trans le) (j0.trans le)),
    (Label.forget_fits ..).mpr (b.ordered_fits qb (k0.trans le) (l0.trans le)),?_⟩,?_,?_⟩
  · exact matched_distinct prime hv ij (by omega) ei.symm apart
  · exact matched_divisor ca (by omega) (by omega) (by omega) (by omega) ei.symm ej.symm
  · exact max_le ((Label.forget_span _).le.trans (a.ordered_span i0 j0))
      ((Label.forget_span _).le.trans (b.ordered_span k0 l0))

/-- All occupied source/representative cells spend the same prime score once. -/
theorem family_charge [hp : Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p))
    (c : Anchor ℓ v p → ZMod p) {Q H h : ℕ} (le : h≤H)
    (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p ∧ c a≠0) (D : Finset (Slot ℓ v p)) (r : Slot ℓ v p → Slot ℓ v p)
    (inside : D⊆S ×ˢ range (h+1)) (represent : ∀ z∈D,r z∈S ×ˢ range (h+1) ∧ r z≠z ∧ entry c (r z)=entry c z) :
    ((parallelPairs D (fun z => (z.1,(r z).1))).card:ℝ)≤(h:ℝ)^2*weightedScore 1 0 p Q H := by
  have cert := comparison_spec prime hv S c le valid D r inside represent
  exact charge_distinct _ (comparison r) hp.out (comparison_inj D r)
    (fun z m => (cert z m).1) (fun z m => (cert z m).2.1) (fun z m => (cert z m).2.2)

#print axioms family_charge
end
end Erdos478.AnchorQuotients.Anchor
