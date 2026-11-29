import Erdos478EvenGapReflection
import Erdos478FactorialEndpointCounts

/-! Even factorial gaps have an even number of rational roots after every separable odd reduction. -/
namespace Erdos478.HalfDeficitDensity
open Polynomial Finset EffectiveResolvent SplittingDensity
noncomputable section

theorem rational_roots_even {p r : ℕ} [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    (sep : (descPochhammer (ZMod p) (2*r)-1).Separable) :
    Even (descPochhammer (ZMod p) (2*r)-1).roots.card := by
  classical
  let F := descPochhammer (ZMod p) (2*r)-1
  let S := F.roots.toFinset
  let f (x : ZMod p) := ((2*r : ℕ) : ZMod p)-1-x
  let L := S.filter fun x => x.val < (f x).val
  let R := S.filter fun x => (f x).val < x.val
  have inv (x) : f (f x)=x := by dsimp [f]; ring
  have pair (x) (hx : x ∈ S) : x ≠ f x ∧ f x ∈ S := by
    have root := (mem_roots sep.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨ne,other⟩ := two_even_roots odd r sep root
    exact ⟨ne,Multiset.mem_toFinset.mpr ((mem_roots sep.ne_zero).mpr other)⟩
  have sizes : L.card = R.card := by
    apply card_nbij' f f
    · intro x hx
      obtain ⟨mem,low⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(pair x mem).2,by simpa only [inv] using low⟩
    · intro x hx
      obtain ⟨mem,hi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(pair x mem).2,by simpa only [inv] using hi⟩
    · exact fun x _ => inv x
    · exact fun x _ => inv x
  have partition : L ∪ R = S := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with l|rr
      · exact (mem_filter.mp l).1
      · exact (mem_filter.mp rr).1
    · intro hx
      rcases lt_trichotomy x.val (f x).val with lt|eq|gt
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,lt⟩)
      · exact ((pair x hx).1 (ZMod.val_injective p eq)).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
  have apart : Disjoint L R := disjoint_left.mpr fun x l rr => (not_lt_of_gt (mem_filter.mp l).2) (mem_filter.mp rr).2
  have count := congrArg card partition
  rw [card_union_of_disjoint apart,sizes] at count
  have literal : S.card = F.roots.card := Multiset.toFinset_card_of_nodup (nodup_roots sep)
  exact ⟨R.card,literal.symm.trans count.symm⟩

#print axioms rational_roots_even
end
end Erdos478.HalfDeficitDensity
