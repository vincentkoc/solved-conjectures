import Green51DifferenceCosets
import Green51MultipleBlockBounds

/-! # Coverage estimates from independent coset restrictions -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I H Y : Type*} [Fintype I] [Fintype H] [AddCommGroup H] [Module (ZMod 2) H] [DecidableEq H]
    [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def block_cover (I : Type*) [Fintype I] (T : Finset (H×Y)) : Finset (I→H→Y) :=
  univ.filter fun f => T⊆univ.biUnion fun i => found_labels T (f i)

theorem block_cases (T : Finset (H×Y)) (r t : ℕ) (room : r*(4*r^2)+t≤T.card) :
    let big := busy_block (trials T) r
    let multi := univ.filter fun f : H→Y => 1<(found_labels T f).card
    block_cover I T ⊆ many_sites I big 1 ∪
      (many_sites I multi r ∪ many_marks I (found_labels T) T t) := by
  classical
  dsimp only
  intro f hf
  by_cases large : ∃ i, f i∈busy_block (trials T) r
  · obtain ⟨i,hi⟩ := large
    apply mem_union_left
    simp only [many_sites,mem_filter,mem_univ,true_and]
    exact card_pos.mpr ⟨i,by simpa only [mem_filter,mem_univ,true_and] using hi⟩
  apply mem_union_right _
  by_cases count : r≤(multiple_sites (found_labels T) f).card
  · apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa [multiple_sites] using count
  apply mem_union_right
  have max (i : I) : (found_labels T (f i)).card≤4*r^2 := by
    have small : (active_rows (trials T) (f i)).card≤4*r^2 := by
      by_contra! h
      exact large ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [found_as_rows]
    exact card_image_le.trans small
  obtain ⟨S,hS,hf⟩ := covered_subfamily (found_labels T) f T r (4*r^2) t (mem_filter.mp hf).2
    max (le_of_not_ge count) room
  simpa only [many_marks,mem_biUnion] using (show ∃ s∈T.powersetCard t, f∈hits I (mark_label (found_labels T)) (s.image some) from ⟨S,hS,hf⟩)

theorem cross_ratio {a b c d : ℕ} (h : a*b≤c*d) (hb : 0<b) (hd : 0<d) :
    (a:ℝ)/d≤(c:ℝ)/b := by
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hb)).mpr
  exact_mod_cast h

theorem site_ratio {A : Type*} [Fintype A] (U : Finset A) (j : ℕ) (ap : 0<Fintype.card A) :
    ((many_sites I U j).card:ℝ)/(Fintype.card A:ℝ)^Fintype.card I ≤
      ((Fintype.card I:ℝ)*((U.card:ℝ)/Fintype.card A))^j := by
  have h := cross_ratio (many_site_count (I:=I) U j) (pow_pos ap _) (pow_pos ap _)
  push_cast at h
  simpa only [←div_pow,mul_div_assoc] using h

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.block_cover
#print axioms Green51RectangularGraphFlats.block_cases
#print axioms Green51RectangularGraphFlats.cross_ratio
#print axioms Green51RectangularGraphFlats.site_ratio
