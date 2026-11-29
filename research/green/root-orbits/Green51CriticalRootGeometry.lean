import Green51CriticalPrimitiveRoots

/-! # Actual binary sumsets of codimension-two largest flat with one orbit of additive roots -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Green51BoundaryPairs Green51HyperplaneRoots Green51HyperplaneAsymptotic Green51PoissonRows Finset Filter Module
open scoped Classical Pointwise Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] [Module.Finite (ZMod 2) V]

noncomputable def rigidFamily (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    [Module.Finite (ZMod 2) V] (k d : ℕ) := univ.filter fun T : Finset (ZMod 2 × V) =>
    maxCosetDim (ZMod 2) (ZMod 2 × V) (T : Set (ZMod 2 × V))=d+1 ∧
    ∃ A : Finset (ZMod 2 × V), A.card=k+1 ∧ A+A=T ∧
      ∀ D : Finset (ZMod 2 × V), D+D=T → ∃ g : ZMod 2 × V, D={g}+A

theorem critical_rigid_geometry (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t))
    {a : ℝ} (below : a<Real.exp (-t)*Real.exp (-Real.exp (-t))) : ∀ᶠ n in atTop,
    a*((volume n).choose (k n):ℝ) < (rigidFamily (Half n) (k n) (n+1)).card := by
  filter_upwards [critical_size_valid k center,(critical_primitive k center).eventually_const_lt below,
    volume_grows.eventually_gt_atTop 2] with n good close large
  have pos : 0<((volume n).choose (k n):ℝ) := by exact_mod_cast Nat.choose_pos good.2
  have enough : 1<Fintype.card (Half n) := lt_trans (by decide : 1<2) large
  have inc : (primitiveRows (Half n) (k n)).image modified ⊆ rigidFamily (Half n) (k n) (n+1) := by
    rintro T ht
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
    obtain ⟨one,rigid⟩ := (primitive_iff_translates good.1 enough B).mp hB
    obtain ⟨sz,u,hu,only⟩ := unique_rows_data good.1 enough B one
    have dim : finrank (ZMod 2) (Half n)=(n+1)+2 := by simp [Half]
    simp only [rigidFamily,mem_filter,mem_univ,true_and]
    exact ⟨one_hole_dimension (n+1) dim large B u hu only,slab {0} B,
      (singleton_root_size B).trans (congrArg (·+1) sz),rfl,rigid⟩
  have bound := card_le_card inc
  rw [card_image_of_injective _ modified_injective] at bound
  exact ((lt_div_iff₀ pos).mp close).trans_le (Nat.cast_le.mpr bound)

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.rigidFamily
#print axioms Green51OneHoleRoots.critical_rigid_geometry
