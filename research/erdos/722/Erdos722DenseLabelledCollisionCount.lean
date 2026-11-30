import Erdos722DenseTranslationConcentration

/-! Count the actual unordered translated block pairs under a labelling from
an arbitrary point set to a finite group. Both orientations of a successful
pair occur, regardless of how many translations realize it. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson
open scoped Classical
noncomputable section
variable {X G : Type*} [Fintype X] [DecidableEq X] [Group G] [Fintype G] [DecidableEq G]

theorem target_swap {k : ℕ} {z : Finset G × Finset G} (hit : z∈regularPairTargets G k) :
    z.swap∈regularPairTargets G k := by
  obtain ⟨src,g,h⟩ := mem_filter.mp hit
  obtain ⟨a,b,apart⟩ := mem_ambientPairs.mp src
  refine mem_filter.mpr ⟨mem_ambientPairs.mpr ⟨b,a,apart.symm⟩,g⁻¹,?_⟩
  change rightImage z.2 g⁻¹=z.1
  change rightImage z.1 g=z.2 at h
  rw [←h,right_image_mul,mul_inv_cancel]
  unfold rightImage
  rw [show (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G from
    Function.Embedding.ext (fun x => mul_one x),map_refl]

def orderedLabelledMatches (D : Finset (Finset X)) (k : ℕ) (e : X ≃ G) :=
  (orderedDisjoint D).filter fun z => (z.1.map e.toEmbedding,z.2.map e.toEmbedding)∈regularPairTargets G k

def labelledCollisionCount (D : Finset (Finset X)) (k : ℕ) (e : X ≃ G) :=
  (orderedLabelledMatches D k e).card / 2

theorem twice_marked_count (D : Finset (Finset G)) {k : ℕ} (kp : 0<k)
    (uniform : ∀ A∈D, A.card=k) (g : Perm G) :
    2*markedCount (orientedSources D) (regularPairTargets G k) g =
      (orderedLabelledMatches D k g).card := by
  let W := orderedLabelledMatches D k g
  let before (z : Finset G × Finset G) := blockIndex z.1<blockIndex z.2
  have sw (z : Finset G × Finset G) (hz : z∈W) : z.swap∈W := by
    obtain ⟨data,dst⟩ := mem_filter.mp hz
    obtain ⟨family,apart⟩ := mem_filter.mp data
    obtain ⟨a,b⟩ := mem_product.mp family
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,apart.symm⟩,target_swap dst⟩
  have neq (z : Finset G × Finset G) (hz : z∈W) : blockIndex z.1≠blockIndex z.2 := by
    intro h
    have eq := block_index_injective h
    obtain ⟨family,apart⟩ := mem_filter.mp (mem_filter.mp hz).1
    have d : Disjoint z.1 z.2 := apart
    rw [eq] at d
    have size := uniform z.2 (mem_product.mp family).2
    have empty : z.2 = ∅ := disjoint_self.mp d
    rw [empty,card_empty] at size
    omega
  have same : (W.filter (fun z => ¬before z)).card=(W.filter before).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro z h
      obtain ⟨hz,rev⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sw z hz,lt_of_le_of_ne (Nat.le_of_not_gt rev) (neq z hz).symm⟩
    · intro z h
      obtain ⟨hz,ord⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sw z hz,Nat.not_lt_of_ge ord.le⟩
    · intro _ _;rfl
    · intro _ _;rfl
  have win : W.filter before = markedWinners (orientedSources D) (regularPairTargets G k) g := by
    ext z
    simp only [W,orderedLabelledMatches,markedWinners,orientedSources,mem_filter,before]
    tauto
  have part := card_filter_add_card_filter_not (s:=W) (p:=before)
  rw [same,win] at part
  simpa only [two_mul,markedCount] using part

theorem actual_marked_count (D : Finset (Finset G)) {k : ℕ} (kp : 0<k)
    (uniform : ∀ A∈D, A.card=k) (g : Perm G) :
    labelledCollisionCount D k g=markedCount (orientedSources D) (regularPairTargets G k) g := by
  unfold labelledCollisionCount
  rw [←twice_marked_count D kp uniform g, Nat.mul_div_cancel_left _ (by decide : 0<2)]

#print axioms target_swap
#print axioms orderedLabelledMatches
#print axioms labelledCollisionCount
#print axioms twice_marked_count
#print axioms actual_marked_count
end
end Erdos722.DenseRegularCollisions
