import Green51OddCircuitBasis

/-! # Independent coordinates adapted to the dense circuit translations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Deleting one circuit element preserves the binary span. -/
theorem erase_span {D C : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C) :
    Submodule.span F ((C.erase p : Finset G) : Set G) = Submodule.span F (C : Set G) := by
  apply le_antisymm (Submodule.span_mono (coe_subset.mpr (erase_subset _ _)))
  apply Submodule.span_le.mpr
  intro z hz
  by_cases eq : z = p
  · subst z
    have h := circuit_complement_sum (singleton_subset_iff.mpr hp) m.2.2.1
    have sum : (∑ b ∈ C.erase p, b) = p := by simpa [sdiff_singleton_eq_erase] using h
    have hmem : (∑ b ∈ C.erase p, b) ∈ Submodule.span F ((C.erase p : Finset G) : Set G) := Submodule.sum_mem _ fun b hb => Submodule.subset_span hb
    rwa [sum] at hmem
  · exact Submodule.subset_span (mem_erase.mpr ⟨eq, hz⟩)

/-- Extend circuit and translation coordinates using additional elements of the direction set. -/
theorem adapted_frame {D C J : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C)
    (indJ : LinearIndepOn F id (J : Set G))
    (dis : Disjoint (Submodule.span F (J : Set G)) (Submodule.span F (C : Set G))) (e : ℕ)
    (rank : Module.finrank F G ≤ (C.erase p).card + e) :
    let B := C.erase p
    ∃ H Z : Finset G, B ⊆ H ∧ J ⊆ H \ B ∧ Z ⊆ (H \ B) \ J ∧ Z ⊆ D ∧
      LinearIndepOn F id (H : Set G) ∧ Z.card ≤ e ∧
      ∀ x ∈ D, x ∈ Submodule.span F (C : Set G) ⊔ (Submodule.span F (J : Set G) ⊔ Submodule.span F (Z : Set G)) := by
  classical
  let B := C.erase p
  let T := B∪J
  have dis' : Disjoint (Submodule.span F (B : Set G)) (Submodule.span F (J : Set G)) := by
    rw [show Submodule.span F (B : Set G) = _ from erase_span m hp]; exact dis.symm
  have ind : LinearIndepOn F id (T : Set G) := by simpa [T, B] using (independent_erase m hp).id_union indJ dis'
  have tj : (T : Set G) ⊆ ((T∪D : Finset G) : Set G) := coe_subset.mpr subset_union_left
  let H := (ind.extend tj).toFinset
  let Z := H \ T
  have th : T ⊆ H := fun x hx => Set.mem_toFinset.mpr (ind.subset_extend tj hx)
  have hsub : H ⊆ T∪D := fun x hx => ind.extend_subset tj (Set.mem_toFinset.mp hx)
  have ih : LinearIndepOn F id (H : Set G) := by simpa [H] using ind.linearIndepOn_extend tj
  have zD : Z ⊆ D := by
    intro x hx
    exact (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have bj : Disjoint (B : Set G) (J : Set G) := by
    apply Set.disjoint_left.mpr
    intro z zb zj
    have zero := Submodule.disjoint_def.mp dis' z (Submodule.subset_span zb) (Submodule.subset_span zj)
    exact indJ.zero_notMem_image ⟨z, zj, zero⟩
  have zcore : Z ⊆ (H \ B) \ J := by
    intro z hz
    obtain ⟨zh, nt⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨zh, fun zb => nt (mem_union_left _ zb)⟩, fun zj => nt (mem_union_right _ zj)⟩
  have hr : H.card ≤ Module.finrank F G := by simpa using ih.linearIndependent.fintype_card_le_finrank
  have room := card_sdiff_add_card_eq_card th
  have bt : B.card ≤ T.card := card_le_card subset_union_left
  refine ⟨H, Z, subset_union_left.trans th, fun z hz => mem_sdiff.mpr ⟨th (mem_union_right _ hz), fun hb => Set.disjoint_left.mp bj hb hz⟩,
    zcore, zD, ih, by change (H \ T).card ≤ e; change Module.finrank F G ≤ B.card + e at rank; omega, ?_⟩
  intro x hx
  have mem : x ∈ Submodule.span F (H : Set G) := by
    simpa [H] using ind.subset_span_extend tj (show x ∈ ((T∪D : Finset G) : Set G) from mem_union_right _ hx)
  apply (Submodule.span_le.mpr ?_ : Submodule.span F (H : Set G) ≤ _) mem
  intro z zh
  by_cases zt : z ∈ T
  · rcases mem_union.mp zt with zb|zj
    · exact Submodule.mem_sup_left (Submodule.subset_span (mem_erase.mp zb).2)
    · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span zj))
  · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span (mem_sdiff.mpr ⟨zh, zt⟩ : z ∈ Z)))

end Green51CircuitContraction
#print axioms Green51CircuitContraction.erase_span
#print axioms Green51CircuitContraction.adapted_frame
