import Green51GirthColouring

/-! # A marked coordinate that vanishes on the span of dense translations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- One coordinate vanishes on the dense span and is one at every unmarked circuit point. -/
theorem marked_colour {D C H J Z : Finset G} (m : ShortestOddCircuit D C) {p : G} (hp : p ∈ C)
    (bh : C.erase p ⊆ H) (jh : J ⊆ H \ (C.erase p)) (zh : Z ⊆ (H \ (C.erase p)) \ J)
    (ind : LinearIndepOn F id (H : Set G)) {i : G} (hi : i ∈ C.erase p) :
    ∃ f : G →ₗ[F] F, (∀ z ∈ C, z ≠ i → f z = 1) ∧ Submodule.span F (J : Set G) ≤ f.ker ∧ ∀ z ∈ Z, f z = 1 := by
  classical
  let B := C.erase p
  obtain ⟨f, fc, fz⟩ := coordinate_colour m hp bh ind hi
  let mask (z : G) : F := if z ∈ J then 1 else 0
  obtain ⟨u, hu⟩ := extend_values ind mask
  have vanishes (z) (hz : z ∈ B) : u z = 0 := by
    rw [hu z (bh hz)]; simp [mask, show z ∉ J from fun hj => (mem_sdiff.mp (jh hj)).2 hz]
  have cp : (∑ z ∈ B, z) = p := by
    simpa [B, sdiff_singleton_eq_erase] using circuit_complement_sum (singleton_subset_iff.mpr hp) m.2.2.1
  have uc (z) (hz : z ∈ C) : u z = 0 := by
    by_cases eq : z = p
    · rw [eq, ←cp, map_sum]; exact sum_eq_zero vanishes
    · exact vanishes z (mem_erase.mpr ⟨eq, hz⟩)
  refine ⟨f + u, fun z hz ne => by simp [fc z hz ne, uc z hz], Submodule.span_le.mpr ?_, ?_⟩
  · intro z hz
    change z ∈ J at hz
    change f z + u z = 0
    rw [fz z (jh hz), hu z (mem_sdiff.mp (jh hz)).1]; simp [mask, hz, ZModModule.add_self]
  · intro z hz
    obtain ⟨zb, nj⟩ := mem_sdiff.mp (zh hz)
    change f z + u z = 1
    rw [fz z zb, hu z (mem_sdiff.mp zb).1]; simp [mask, nj]

end Green51CircuitContraction
#print axioms Green51CircuitContraction.marked_colour
