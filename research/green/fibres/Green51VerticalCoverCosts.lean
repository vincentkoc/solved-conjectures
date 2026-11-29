import Green51BilinearGraph

/-! # Covering the vertical sums with rooted sets -/

namespace Green51FibreDefect
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]
def Good (R S : Finset G) : Prop := 0 ∈ S ∧ S+S ⊆ R
def Cover (R : Finset G) (C : Finset (Finset G)) : Prop :=
  (∀ S ∈ C, Good R S) ∧ ∀ x ∈ R, ∃ S ∈ C, x ∈ S+S
def cost (M : ℕ) (C : Finset (Finset G)) : ℕ := ∑ S ∈ C, (M-S.card)

theorem pair_good {R : Finset G} (zero : 0 ∈ R) {x : G} (hx : x ∈ R) : Good R {0, x} := by
  refine ⟨by simp, ?_⟩
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hv
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [ZModModule.add_self, hx, zero]

theorem cover_exists {R : Finset G} (zero : 0 ∈ R) : ∃ C, Cover R C := by
  let C := R.image (fun x => ({0, x} : Finset G))
  refine ⟨C, ?_, ?_⟩
  · intro S h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact pair_good zero hx
  · intro x hx
    refine ⟨{0, x}, mem_image_of_mem _ hx, ?_⟩
    exact mem_add.mpr ⟨0, by simp, x, by simp, zero_add _⟩

theorem trim {R : Finset G} {C : Finset (Finset G)} (h : Cover R C) :
    ∃ B ⊆ C, B.card ≤ R.card ∧ Cover R B := by
  classical
  choose select member hits using (fun x : R => h.2 x x.property)
  let B := univ.image select
  have sub : B ⊆ C := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact member x
  refine ⟨B, sub, ?_, fun s hs => h.1 s (sub hs), fun x hx => ?_⟩
  · simpa only [card_univ, Fintype.card_coe] using (card_image_le (s := (univ : Finset R)) (f := select))
  · let y : R := ⟨x, hx⟩
    exact ⟨select y, mem_image_of_mem _ (mem_univ y), hits y⟩

theorem cheapest {R : Finset G} (zero : 0 ∈ R) (M : ℕ) :
    ∃ C, Cover R C ∧ C.card ≤ R.card ∧ ∀ B, Cover R B → cost M C ≤ cost M B := by
  classical
  obtain ⟨T, good⟩ := cover_exists zero
  let P := univ.filter (Cover R)
  have mem : T ∈ P := mem_filter.mpr ⟨mem_univ _, good⟩
  obtain ⟨C, hC, minimal⟩ := exists_min_image P (cost M) ⟨T, mem⟩
  obtain ⟨B, sub, few, cover⟩ := trim (mem_filter.mp hC).2
  refine ⟨B, cover, few, fun D hD => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (by intros; omega)).trans
    (minimal _ (mem_filter.mpr ⟨mem_univ _, hD⟩))
end Green51FibreDefect

#print axioms Green51FibreDefect.Good
#print axioms Green51FibreDefect.Cover
#print axioms Green51FibreDefect.cost
#print axioms Green51FibreDefect.pair_good
#print axioms Green51FibreDefect.cover_exists
#print axioms Green51FibreDefect.trim
#print axioms Green51FibreDefect.cheapest
