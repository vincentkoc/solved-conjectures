import Green51SliceCosetIncidence
import Green51MarkedCellOccupancy

/-! # Counting all point colorings that cover a fixed affine target -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise
local notation "F" => ZMod 2
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

noncomputable def hitting_codes {n : ℕ} (c : Y) (U : Finset (Cube n)) : Finset (Cube n→Y) :=
  univ.filter fun f => U ⊆ marked c f+marked c f

noncomputable def code_share {n : ℕ} (B : Finset (Cube n→Y)) : ℝ :=
  (B.card:ℝ)/(Fintype.card Y:ℝ)^Fintype.card (Cube n)

theorem chart_count {n : ℕ} (c : Y) (U : Finset (Cube n)) (K H : Submodule F (Cube n))
    (e : (K×H)≃ₗ[F] Cube n) (embed : ∀ z : H,e (0,z)=(z:Cube n)) :
    (hitting_codes c U).card ≤ (cell_cover K c (target_letters H U)).card := by
  classical
  let E := restrict_cube (Y:=Y) e.toEquiv
  have sub : (hitting_codes c U).map E.toEmbedding ⊆ cell_cover K c (target_letters H U) := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hg
    simp only [cell_cover,mem_filter,mem_univ,true_and]
    intro z hz
    obtain ⟨nz,hzU⟩ := (mem_filter.mp hz).2
    obtain ⟨i,ok⟩ := restricted_sum K H e embed c f nz ((mem_filter.mp hf).2 hzU)
    exact mem_biUnion.mpr ⟨i,mem_univ _,ok⟩
  simpa only [card_map] using card_le_card sub

theorem chart_probability {n : ℕ} (c : Y) (U : Finset (Cube n)) (K H : Submodule F (Cube n))
    (e : (K×H)≃ₗ[F] Cube n) (embed : ∀ z : H,e (0,z)=(z:Cube n)) :
    code_share (hitting_codes c U) ≤ cell_fraction K c (target_letters H U) := by
  have size : Fintype.card (Cube n) = Fintype.card H*Fintype.card K := by
    simpa only [Fintype.card_prod,Nat.mul_comm] using (Fintype.card_congr e.toEquiv).symm
  unfold code_share cell_fraction
  have fun_size : Fintype.card (H→Y) = Fintype.card Y ^ Fintype.card H := Fintype.card_fun
  rw [fun_size,Nat.cast_pow,←pow_mul,←size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast chart_count c U K H e embed

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.hitting_codes
#print axioms Green51UniformSliceFlatLaw.code_share
#print axioms Green51UniformSliceFlatLaw.chart_count
#print axioms Green51UniformSliceFlatLaw.chart_probability
