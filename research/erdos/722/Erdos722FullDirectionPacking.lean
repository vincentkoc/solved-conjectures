import Erdos722DerangementCollisionRows

/-! At critical block size, one relabelling simultaneously avoids an entire
list of up to v prescribed derangements at all sufficiently large orders. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv Filter CriticalDirections
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem avoids_collisions {r : ℕ} (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (s g : Perm X)
    (avoid : ∀ i : Kind r,∀ a∈sources r D i,∀ b∈targets r s i,mapped g a≠b) :
    ∀ A∈D,∀ B∈D,(A.map g.toEmbedding).map s.toEmbedding≠B.map g.toEmbedding := by
  intro A ha B hb matchAB
  by_cases same : A=B
  · subst B
    have hs := (stableBlocks_spec s (2*r) (A.map g.toEmbedding)).mpr ⟨by rw [card_map,u A ha],matchAB⟩
    exact avoid none (A,A) (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hs) rfl
  · let t := (B∩A).card
    obtain ⟨j,ht⟩ := distinct_index (show t<r from thin B hb A ha (Ne.symm same))
    let i : Kind r := some j
    have inside : (A,B)∈sources r D i := (mem_pairs ..).mpr ⟨ha,hb,ht.symm⟩
    have seed : A.map g.toEmbedding∈HigherRegularPacking.overlapClass s (2*r) (trace r i) := by
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,u A ha]⟩,?_⟩
      rw [matchAB,←map_inter,card_map]
      exact ht.symm
    have target : shifted s (A.map g.toEmbedding)∈targets r s i := mem_image_of_mem _ seed
    exact avoid i _ inside _ target (Prod.ext rfl matchAB.symm)

theorem avoid_full_list {r : ℕ} (hr : 2≤r) (large : 8*r≤Fintype.card X)
    (room : 3*binomialFactor (4*r)≤Fintype.card X)
    (budget : 8*((4*r:ℕ):ℝ)*totalLoad (Fintype.card X) r≤1)
    (D : Finset (Finset X)) (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (S : Finset (Perm X)) (free : ∀ s∈S,∀ x,s x≠x) (cap : S.card≤Fintype.card X) :
    ∃ g : Perm X,∀ s∈S,∀ A∈D,∀ B∈D,(A.map g.toEmbedding).map s.toEmbedding≠B.map g.toEmbedding := by
  let v := Fintype.card X
  let k := 2*r
  let T := fun z : S × Kind r => trace r z.2
  let P := fun z : S × Kind r => sources r D z.2
  let Q := fun z : S × Kind r => targets r z.1.val z.2
  have vp : 0<v := by dsimp [v];omega
  have h (z : S × Kind r) (x : X) := incidence_ceiling hr large room D u thin z.1.val (free _ z.1.property) x z.2
  have src (x : X) : (∑ z,(through (P z) x).card*(Q z).card*rowWeight v k (T z))≤totalLoad v r := by
    apply sum_directions S cap vp
    intro z
    exact (mass_weight ..).symm.trans_le (h z x).1
  have dst (x : X) : (∑ z,(P z).card*(through (Q z) x).card*rowWeight v k (T z))≤totalLoad v r := by
    apply sum_directions S cap vp
    intro z
    exact (mass_weight ..).symm.trans_le (h z x).2
  obtain ⟨g,good⟩ := avoid_marked_tables P Q k T (totalLoad v r)
    (fun z => sources_profile u _) (fun z => targets_profile r _ _)
    (fun z => small_weight hr (by omega) z.2)
    src dst (totalLoad_nonneg v r) (by simpa [k,v,←Nat.mul_assoc] using budget)
  exact ⟨g,fun s hs => avoids_collisions D u thin s g (fun i => good (⟨s,hs⟩,i))⟩

theorem eventually_avoid_full_list {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,∀ (X : Type*) [Fintype X] [DecidableEq X],Fintype.card X=v →
      ∀ D : Finset (Finset X),(∀ A∈D,A.card=2*r) → (∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) →
      ∀ S : Finset (Perm X),(∀ s∈S,∀ x,s x≠x) → S.card≤v →
      ∃ g : Perm X,∀ s∈S,∀ A∈D,∀ B∈D,(A.map g.toEmbedding).map s.toEmbedding≠B.map g.toEmbedding := by
  filter_upwards [eventual_load_budget hr,eventually_ge_atTop (8*r),
    eventually_ge_atTop (3*binomialFactor (4*r))] with v bud big cut
  intro X _ _ order D u thin S free cap
  subst v
  exact avoid_full_list (by omega) big cut bud D u thin S free cap

#print axioms avoid_full_list
#print axioms eventually_avoid_full_list
end
end Erdos722.CriticalOrbitPacking
