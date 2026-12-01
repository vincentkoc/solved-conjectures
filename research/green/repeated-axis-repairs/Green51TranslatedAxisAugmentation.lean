import Green51SlopeCollisionLists

/-! # Extending a root by a safe translated pair of lines -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51RepeatedAxes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

def raw (s : K) := line s ∪ line (s+1)

noncomputable def admissible (D W : Finset (K × K)) (s : K) (w : K × K) :=
  (raw s).filter fun u => (∀ v ∈ raw s,u+v ∉ D) ∧ (∀ a ∈ W,u+w+a ∉ D)

noncomputable def augment (D W : Finset (K × K)) (s : K) (w : K × K) :=
  W ∪ (admissible D W s w).image (fun u => u+w)

theorem pair_two (v : K × K) : v+v=0 :=
  Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)

theorem augment_bound (D W : Finset (K × K)) (s : K) (w : K × K) :
    W ⊆ augment D W s w ∧ (augment D W s w).card ≤ W.card+2*Fintype.card K := by
  refine ⟨subset_union_left,?_⟩
  have cap : (raw s).card ≤ 2*Fintype.card K := by
    have := card_union_le (line s) (line (s+1))
    rw [line_card,line_card] at this
    exact this.trans_eq (by ring)
  have inc : admissible D W s w ⊆ raw s := filter_subset _ _
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ((card_le_card inc).trans cap)) _)

theorem augment_safe (D W : Finset (K × K)) (safe : Disjoint (W+W) D) (s : K) (w : K × K) :
    Disjoint (augment D W s w + augment D W s w) D := by
  classical
  apply disjoint_left.mpr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  rcases mem_union.mp ha with wa|na <;> rcases mem_union.mp hb with wb|nb
  · exact disjoint_left.mp safe (add_mem_add wa wb)
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp nb
    simpa only [add_comm a (u+w)] using (mem_filter.mp hu).2.2 a wa
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp na
    exact (mem_filter.mp hu).2.2 b wb
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp na
    obtain ⟨v,hv,rfl⟩ := mem_image.mp nb
    rw [add_add_add_comm u w v w,pair_two,add_zero]
    exact (mem_filter.mp hu).2.1 v (mem_filter.mp hv).1

def badMoves (D W : Finset (K × K)) (s : K) (z : K × K) :=
  ((D+W).image fun a => a-first s z) ∪ ((D+W).image fun a => a-second s z)

theorem moves_bound (D W : Finset (K × K)) (s : K) (z : K × K) :
    (badMoves D W s z).card ≤ 2*D.card*W.card := by
  have a : ((D+W).image fun t => t-first s z).card ≤ (D+W).card := card_image_le
  have b : ((D+W).image fun t => t-second s z).card ≤ (D+W).card := card_image_le
  have c : (D+W).card ≤ D.card*W.card := Finset.card_add_le
  exact (card_union_le _ _).trans (by rw [Nat.mul_assoc];omega)

theorem local_success (D W : Finset (K × K)) (zero : 0 ∉ D) {z : K × K} (allow : z ∉ D)
    {s : K} (slopes : s ∉ badSlopes D z) {w : K × K} (move : w ∉ badMoves D W s z) :
    z ∈ augment D W s w + augment D W s w := by
  classical
  obtain ⟨p,q,eq⟩ := split_coordinate s z
  have cross {u a : K × K} (ha : a ∈ W) (h : u+w+a ∈ D) : u+w ∈ D+W := by
    have hit := add_mem_add h ha
    rwa [add_assoc (u+w),pair_two,add_zero] at hit
  have left : first s z ∈ admissible D W s w := by
    apply mem_filter.mpr
    refine ⟨mem_union_left _ p,(fun v h => (good_split D zero allow slopes v h).1),?_⟩
    intro a ha h
    exact move (mem_union_left _ (mem_image.mpr ⟨_,cross ha h,by abel⟩))
  have right : second s z ∈ admissible D W s w := by
    apply mem_filter.mpr
    refine ⟨mem_union_right _ q,(fun v h => (good_split D zero allow slopes v h).2),?_⟩
    intro a ha h
    exact move (mem_union_right _ (mem_image.mpr ⟨_,cross ha h,by abel⟩))
  exact mem_add.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ left),_,mem_union_right _ (mem_image_of_mem _ right),by
    rw [add_add_add_comm,pair_two,add_zero,eq]⟩

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.pair_two
#print axioms Green51RepeatedAxes.augment_bound
#print axioms Green51RepeatedAxes.augment_safe
#print axioms Green51RepeatedAxes.moves_bound
#print axioms Green51RepeatedAxes.local_success
