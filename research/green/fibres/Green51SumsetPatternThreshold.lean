import Green51AllFibrePatterns

/-! # Exact dimension threshold for all patterns on one subspace -/

namespace Green51FibreGraphs
open Finset
open scoped Pointwise Classical
theorem drop_coordinates {d m : ℕ} (le : m ≤ d) :
    ∃ L : Cube d →ₗ[F] Cube m, Function.Surjective L := by
  let L : Cube d →ₗ[F] Cube m := LinearMap.pi (fun i : Fin m =>
    LinearMap.proj (R := F) (φ := fun _ : Fin d => F) (⟨i.val, lt_of_lt_of_le i.isLt le⟩:Fin d))
  refine ⟨L, fun v => ⟨fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0, ?_⟩⟩
  ext i
  change (if h : i.val < m then v ⟨i.val, h⟩ else 0) = v i
  simp [i.isLt]

def missing_corner : Finset (Cube 2) := univ.erase (fun _ => 1)
theorem corner_not_sumset : ∀ B : Finset (Cube 2), B+B ≠ missing_corner := by decide +kernel

theorem zero_fails (m : ℕ) (hm : 2 ≤ m) :
    ¬∀ R : Finset (Cube m), 0 ∈ R → ∃ A : Finset (Cube 0×Cube m), Exact R A := by
  classical
  obtain ⟨L, onto⟩ := drop_coordinates hm
  let R := univ.filter fun x : Cube m => L x ∈ missing_corner
  have zero : (0 : Cube 2) ∈ missing_corner := by decide +kernel
  intro all
  obtain ⟨A, ok⟩ := all R (by simpa [R] using zero)
  let f (p : Cube 0×Cube m) := L p.2
  let B := A.image f
  apply corner_not_sumset B
  ext v
  constructor
  · intro h
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_add.mp h
    obtain ⟨⟨x, b⟩, hb, rfl⟩ := mem_image.mp hi
    obtain ⟨⟨y, c⟩, hc, rfl⟩ := mem_image.mp hj
    have p : (0, b+c) ∈ A+A := mem_add.mpr ⟨(x, b), hb, (y, c), hc, Prod.ext (Subsingleton.elim _ _) rfl⟩
    have t : b+c ∈ R := ((ok _ _).mp p).resolve_left (not_not.mpr rfl)
    simpa [R, f] using t
  · intro hv
    obtain ⟨b, rfl⟩ := onto v
    have t : b ∈ R := mem_filter.mpr ⟨mem_univ _, hv⟩
    obtain ⟨⟨x, c⟩, hc, ⟨y, d⟩, hd, e⟩ := mem_add.mp ((ok 0 b).mpr (Or.inr t))
    exact mem_add.mpr ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hd, by
      change L c+L d = L b; rw [← map_add]; exact congrArg L (congrArg Prod.snd e)⟩

theorem universal_iff (m n : ℕ) (hm : 2 ≤ m) :
    (∀ R : Finset (Cube m), 0 ∈ R → ∃ A : Finset (Cube n×Cube m), Exact R A) ↔ m+2 ≤ n := by
  cases n with
  | zero => exact iff_of_false (zero_fails _ hm) (by omega)
  | succ n => exact all_patterns _ _ hm (by omega)
end Green51FibreGraphs

#print axioms Green51FibreGraphs.drop_coordinates
#print axioms Green51FibreGraphs.missing_corner
#print axioms Green51FibreGraphs.corner_not_sumset
#print axioms Green51FibreGraphs.zero_fails
#print axioms Green51FibreGraphs.universal_iff
