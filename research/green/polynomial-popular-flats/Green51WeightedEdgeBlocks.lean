import Green51BlockExponentialCounts
import Green51IndependentRowBlocks

/-! # Large total edge counts force a busy block or many occupied blocks -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51PolynomialPopularFlats
open scoped Classical
variable {I A Y : Type*} [Fintype I] [Fintype A] [DecidableEq A] [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def site_set {X : Type*} (U : Finset X) (g : I→X) := univ.filter fun i => g i∈U

theorem site_mem {X : Type*} (U : Finset X) (g : I→X) (i : I) : i∈site_set U g ↔ g i∈U := by simp [site_set]

theorem many_sites_iff {X : Type*} [Fintype X] (U : Finset X) (g : I→X) (t : ℕ) :
    g∈many_sites I U t ↔ t≤(site_set U g).card := by simp [many_sites,site_set]

noncomputable def occupied (C : Finset (A×A×Y)) : Finset (A→Y) :=
  univ.filter fun f => (active_rows C f).Nonempty

noncomputable def heavy_blocks (I : Type*) [Fintype I] (C : Finset (A×A×Y)) (v : ℕ) : Finset (I→A→Y) :=
  univ.filter fun g => v≤∑ i : I, (active_rows C (g i)).card

theorem occupied_count (C : Finset (A×A×Y)) (loops : ∀ p∈C, p.1≠p.2.1) :
    (occupied C).card*Fintype.card Y≤C.card*Fintype.card Y^Fintype.card A := by
  have h := forest_frequency C 1 (occupied C) (by
    intro f hf
    obtain ⟨p,hp⟩ := (mem_filter.mp hf).2
    obtain ⟨hc,ok⟩ := mem_filter.mp hp
    exact ⟨[p],rfl,by simp [fresh,ends,loops p hc],by simpa using And.intro hc ok⟩)
  simpa using h

theorem sum_active (g : I→A→Y) (C : Finset (A×A×Y)) (r : ℕ)
    (no : ∀ i, g i∉busy_block C r) :
    (∑ i : I, (active_rows C (g i)).card)≤4*r^2*(site_set (occupied C) g).card := by
  classical
  let D := site_set (occupied C) g
  have small (i : I) : (active_rows C (g i)).card≤4*r^2 := by
    simpa [busy_block] using no i
  have eq : (∑ i : I, (active_rows C (g i)).card)=∑ i∈D, (active_rows C (g i)).card := by
    symm;apply sum_subset (subset_univ _)
    intro i _ hi
    have empty : ¬(active_rows C (g i)).Nonempty := by simpa only [D,site_mem,occupied,mem_filter,mem_univ,true_and] using hi
    simp [not_nonempty_iff_eq_empty.mp empty]
  rw [eq]
  calc
    _ ≤ ∑ _i∈D, 4*r^2 := sum_le_sum fun i _ => small i
    _ = _ := by simp [D,Nat.mul_comm]

theorem block_dichotomy (C : Finset (A×A×Y)) (r t v : ℕ) (rp : 0<r) (room : 4*r^2*t≤v) :
    heavy_blocks I C v⊆many_sites I (busy_block C r) 1∪many_sites I (occupied C) t := by
  classical
  intro g hg
  by_cases yes : ∃ i, g i∈busy_block C r
  · obtain ⟨i,hi⟩ := yes
    exact mem_union_left _ ((many_sites_iff _ _ _).mpr (card_pos.mpr ⟨i,(site_mem _ _ _).mpr hi⟩))
  apply mem_union_right
  have n := sum_active g C r (by simpa using yes)
  have high := (mem_filter.mp hg).2
  exact (many_sites_iff _ _ _).mpr (Nat.le_of_mul_le_mul_left (room.trans (high.trans n)) (by positivity))

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.site_set
#print axioms Green51PolynomialPopularFlats.site_mem
#print axioms Green51PolynomialPopularFlats.many_sites_iff
#print axioms Green51PolynomialPopularFlats.occupied
#print axioms Green51PolynomialPopularFlats.heavy_blocks
#print axioms Green51PolynomialPopularFlats.occupied_count
#print axioms Green51PolynomialPopularFlats.sum_active
#print axioms Green51PolynomialPopularFlats.block_dichotomy
