import Green51MarkedPointSamples
import Green51SparseCosetOccupancy

/-! # Pairs contributing a sum in a single marked cell -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51UniformSliceFlatLaw
open scoped Classical
variable {L Y : Type*} [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

def cell_sums (c : Y) (f : L→Y) : Finset L :=
  ((marked c f).powersetCard 2).image fun e => ∑ x ∈ e, x

theorem cell_sums_card (c : Y) (f : L→Y) :
    (cell_sums c f).card ≤ (marked c f).card.choose 2 :=
  card_image_le.trans (le_of_eq (card_powersetCard ..))

theorem multiple_implies_three {c : Y} {f : L→Y} (h : 1 < (cell_sums c f).card) :
    3 ≤ (marked c f).card := by
  have cmp := cell_sums_card c f
  by_contra! lt
  have few := Nat.choose_le_choose 2 (show (marked c f).card ≤ 2 by omega)
  norm_num at few
  omega

theorem mem_forced {c : Y} {f : L→Y} {P : Finset L} :
    f ∈ forced c P ↔ P ⊆ marked c f := by
  classical
  rw [forced,Fintype.mem_piFinset]
  constructor
  · intro h x hx
    simpa [marked,hx] using h x
  · intro h x
    by_cases hx : x∈P
    · simpa [marked,hx] using h hx
    · simp [hx]

def marked_at_least (c : Y) (r : ℕ) : Finset (L→Y) :=
  univ.filter fun f => r ≤ (marked c f).card

theorem marked_tail (c : Y) (r : ℕ) :
    (marked_at_least (L:=L) c r).card * Fintype.card Y^r ≤ Fintype.card L^r * Fintype.card (L→Y) := by
  classical
  let P := (univ : Finset L).powersetCard r
  have sub : marked_at_least c r ⊆ P.biUnion (forced c) := by
    intro f hf
    obtain ⟨T,hT,size⟩ := exists_subset_card_eq (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,mem_forced.mpr hT⟩
  have u := scaled_union_le P (forced c) (Fintype.card Y^r) (Fintype.card (L→Y)) (by
    intro p hp
    rw [←(mem_powersetCard.mp hp).2,Fintype.card_fun]
    exact (forced_card c p).le)
  have cnt : P.card ≤ Fintype.card L^r := by simpa [P] using Nat.choose_le_pow (Fintype.card L) r
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (u.trans (Nat.mul_le_mul_right _ cnt))

theorem individual_sum_count (c : Y) (z : L) :
    (univ.filter (fun f : L→Y => z ∈ cell_sums c f)).card * Fintype.card Y^2 ≤
      Fintype.card L * Fintype.card (L→Y) := by
  classical
  let E := sum_edges (univ : Finset L) {z}
  have sub : (univ.filter (fun f : L→Y => z ∈ cell_sums c f)) ⊆ E.biUnion (forced c) := by
    intro f hf
    obtain ⟨e,he,hs⟩ := mem_image.mp (mem_filter.mp hf).2
    obtain ⟨inside,two⟩ := mem_powersetCard.mp he
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,two⟩,mem_singleton.mpr hs⟩,
      mem_forced.mpr inside⟩
  have union := scaled_union_le E (forced c) (Fintype.card Y^2) (Fintype.card (L→Y)) (by
    intro e he
    rw [←(edge_shape he).2.1,Fintype.card_fun]
    exact (forced_card c e).le)
  have cnt : E.card ≤ Fintype.card L := by simpa [E] using edge_universe ({z}:Finset L)
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (union.trans (Nat.mul_le_mul_right _ cnt))

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.cell_sums
#print axioms Green51UniformSliceFlatLaw.cell_sums_card
#print axioms Green51UniformSliceFlatLaw.multiple_implies_three
#print axioms Green51UniformSliceFlatLaw.mem_forced
#print axioms Green51UniformSliceFlatLaw.marked_at_least
#print axioms Green51UniformSliceFlatLaw.marked_tail
#print axioms Green51UniformSliceFlatLaw.individual_sum_count
