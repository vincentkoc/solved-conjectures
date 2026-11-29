import Mathlib

/-! # Shattered directions and coordinate subcubes -/

open Finset
open scoped FinsetFamily

namespace Green51Shattering
variable {ι : Type*} [DecidableEq ι]

/-- The family contains a complete coordinate cube on the given directions. -/
def HasCube (A : Finset (Finset ι)) (T : Finset ι) : Prop :=
  ∃ s : Finset ι, T ⊆ s ∧ ∀ v ⊆ T, s \ v ∈ A

private theorem compress_directions (A : Finset (Finset ι)) (T : Finset ι) :
    ∃ G : Finset (Finset ι), G.card = A.card ∧ G.shatterer ⊆ A.shatterer ∧
      ∀ s ∈ G, T ⊆ s → ∀ v ⊆ T, s \ v ∈ A := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨A, rfl, Subset.rfl, ?_⟩
    intro s hs _ v hv
    simpa [Finset.subset_empty.mp hv] using hs
  | @insert a T ha ih =>
    obtain ⟨G, size, sh, top⟩ := ih
    refine ⟨𝓓 a G, (Down.card_compression a G).trans size,
      (shatterer_compress_subset_shatterer a G).trans sh, ?_⟩
    intro s hs ts v vt
    have as_ : a ∈ s := ts (mem_insert_self _ _)
    have ts' : T ⊆ s := (subset_insert a T).trans ts
    have both : s ∈ G ∧ s.erase a ∈ G := by
      simpa [Down.mem_compression, insert_eq_of_mem as_] using hs
    by_cases av : a ∈ v
    · have er : T ⊆ s.erase a := by
        intro i hi
        exact mem_erase.mpr ⟨fun eq => ha (eq ▸ hi), ts' hi⟩
      have vt' : v.erase a ⊆ T := by
        intro i hi
        exact (mem_insert.mp (vt (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
      have h := top (s.erase a) both.2 er (v.erase a) vt'
      have eq : s.erase a \ v.erase a = s \ v := by ext i; simp only [mem_sdiff,mem_erase]; grind
      rwa [eq] at h
    · apply top s both.1 ts' v
      intro i hi
      exact (mem_insert.mp (vt hi)).resolve_left (fun eq => av (eq ▸ hi))

/-- If a shattered set contains directions that never form a cube, every intermediate
direction set contributes one to the shattering excess. -/
theorem cube_defect {A : Finset (Finset ι)} {T U : Finset ι}
    (tu : T ⊆ U) (sh : A.Shatters U) (miss : ¬ HasCube A T) :
    A.card + 2^(U.card - T.card) ≤ A.shatterer.card := by
  classical
  obtain ⟨G, size, inc, top⟩ := compress_directions A T
  have lost : Icc T U ⊆ A.shatterer \ G.shatterer := by
    intro v hv
    obtain ⟨tv, vu⟩ := mem_Icc.mp hv
    refine mem_sdiff.mpr ⟨mem_shatterer.mpr (sh.mono_right vu), ?_⟩
    intro mem
    obtain ⟨s, hs, vs⟩ := (mem_shatterer.mp mem).exists_superset
    exact miss ⟨s, tv.trans vs, top s hs (tv.trans vs)⟩
  have count := card_le_card lost
  rw [card_Icc_finset tu, card_sdiff_of_subset inc] at count
  have order := card_le_card inc
  have size' := G.card_le_card_shatterer
  omega

end Green51Shattering

#print axioms Green51Shattering.HasCube
#print axioms Green51Shattering.cube_defect
