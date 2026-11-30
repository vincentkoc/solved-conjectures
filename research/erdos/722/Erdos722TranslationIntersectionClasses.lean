import Erdos722RegularLabellingRates
import Erdos722OrderedBlockPairOrbit
import Erdos722IntersectionSphereCount
import Erdos722LocalOverlapMoments

/-! Count prescribed translation matches separately for each source intersection size. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv GlobalOverlap CyclicPacking BlockRefinements
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def overlapClass (τ : Perm X) (k j : ℕ) : Finset (Finset X) :=
  ((univ : Finset X).powersetCard k).filter fun U => ((U.map τ.toEmbedding)∩U).card=j

theorem equal_label_rate (τ : Perm X) {A B C : Finset X}
    (size : B.card=C.card) (rank : (B∩A).card=(C∩A).card) :
    (labelHits A B τ).card=(labelHits A C τ).card := by
  obtain ⟨u,fix,rot⟩ := pair_over_fixed size rank
  have eq (g : Perm X) : g*u∈labelHits A B τ ↔ g∈labelHits A C τ := by
    have comp (S : Finset X) : S.map (g*u).toEmbedding=(S.map u.toEmbedding).map g.toEmbedding := by
      rw [map_map];rfl
    have member (l : Perm X) (D : Finset X) : l∈labelHits A D τ ↔ translateMatch A D τ l :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [member,member]
    simp only [translateMatch,comp,fix,rot]
  have onto : (labelHits A C τ).image (·*u)=labelHits A B τ := by
    ext g
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (eq z).mpr hz
    · intro hg
      have back : g*u⁻¹*u=g := by simp
      exact mem_image.mpr ⟨g*u⁻¹,(eq _).mp (back.symm ▸ hg),back⟩
  rw [←onto,card_image_of_injective _ (fun _ _ h => mul_right_cancel h)]

theorem sphere_label_bound (τ : Perm X) {A B : Finset X} {k j : ℕ}
    (sa : A.card=k) (sb : B.card=k) (overlap : (B∩A).card=j) :
    (k.choose j*(Fintype.card X-k).choose (k-j))*(labelHits A B τ).card ≤
      (blockHit (overlapClass τ k j) A).card := by
  let S := sphere (univ : Finset X) A k j
  let H := fun C => labelHits A C τ
  have jk : j≤k := by rw [←overlap,←sb];exact card_le_card inter_subset_left
  have sc : S.card=k.choose j*(Fintype.card X-k).choose (k-j) := by
    simp only [S,sphere_card (subset_univ A) jk,sa,card_univ]
  have per (C : Finset X) (hc : C∈S) : (H B).card=(H C).card := by
    obtain ⟨mem,rk⟩ := mem_filter.mp hc
    exact equal_label_rate τ (sb.trans (mem_powersetCard.mp mem).2.symm) (overlap.trans rk.symm)
  have row (g : Perm X) : loadAt S H g ≤ if g∈blockHit (overlapClass τ k j) A then 1 else 0 := by
    by_cases ok : g∈blockHit (overlapClass τ k j) A
    · rw [if_pos ok]
      apply card_le_one.mpr
      intro C hc D hd
      have h := (mem_filter.mp (mem_filter.mp hc).2).2
      have h' := (mem_filter.mp (mem_filter.mp hd).2).2
      exact map_injective g.toEmbedding (h.symm.trans h')
    · rw [if_neg ok]
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro C hc
      obtain ⟨hs,hit⟩ := mem_filter.mp hc
      have v := (mem_filter.mp hit).2
      apply ok
      apply mem_filter.mpr
      refine ⟨mem_univ _,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,sa]⟩,?_⟩⟩
      rw [show (A.map g.toEmbedding).map τ.toEmbedding=C.map g.toEmbedding from v,←map_inter,card_map]
      exact (mem_filter.mp hs).2
  calc
    _=∑ _C∈S,(H B).card := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,sc]
    _=∑ C∈S,(H C).card := sum_congr rfl per
    _=∑ g : Perm X,loadAt S H g := by simpa only [univ_inter] using (load_total S H univ).symm
    _≤∑ g : Perm X,if g∈blockHit (overlapClass τ k j) A then 1 else 0 := sum_le_sum (fun g _ => row g)
    _=_ := by simp

#print axioms equal_label_rate
#print axioms sphere_label_bound
end
end Erdos722.HigherRegularPacking
