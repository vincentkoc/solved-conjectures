import Green51PlantedFlatTail
import Green51UniformSliceFlatTail

/-! # A union bound over arbitrary planted affine subspaces -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats Green51UniformSliceFlatLaw
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

def can_plant {n : ℕ} (A : Finset (Cube n)) (k u : ℕ) : Prop :=
  ∃ R : Finset (Cube n), R.card ≤ u ∧ ∃ (H : Submodule F (Cube n)) (v : Cube n), k ≤ Module.finrank F H ∧
    v +ᵥ (H:Set (Cube n)) ⊆ (↑((A∪R)+(A∪R)):Set (Cube n))

noncomputable def vulnerable (n s : ℕ) :=
  ((univ:Finset (Cube n)).powersetCard s).filter fun A => can_plant A (plant_dim n) (safe_insertions (plant_dim n))

noncomputable def patchable_codes (n m : ℕ) : Finset (Cube n→Cube m) :=
  univ.filter fun f => can_plant (marked 0 f) (plant_dim n) (safe_insertions (plant_dim n))

theorem flatten_codes (n m : ℕ) :
    patchable_codes n m ⊆ (Green51SidonThinning.targets (plant_dim n) univ).biUnion
      (fun U => patch_codes (0:Cube m) U (safe_insertions (plant_dim n))) := by
  intro f hf
  obtain ⟨R,rs,H,v,dim,inc⟩ := (mem_filter.mp hf).2
  obtain ⟨U,mem,hit⟩ := Green51SidonThinning.witness_target (subset_univ _) H v dim inc
  exact mem_biUnion.mpr ⟨U,mem,mem_filter.mpr ⟨mem_univ _,R,rs,hit⟩⟩

theorem flat_union_tail {n m : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n) :
    (2:ℝ)^(2*n+m+3)*code_share (patchable_codes n m) ≤ 3 := by
  classical
  let T := Green51SidonThinning.targets (plant_dim n) (univ:Finset (Cube n))
  let k := plant_dim n
  let u := safe_insertions k
  let d := n*(k+1)
  let g := n*(k+3)+m+3
  let W := (Fintype.card (Cube m):ℝ)^Fintype.card (Cube n)
  have wp : 0<W := by dsimp [W];positivity
  have raw := (card_le_card (flatten_codes n m)).trans card_biUnion_le
  have union : code_share (patchable_codes n m) ≤ ∑ U∈T, code_share (patch_codes (0:Cube m) U u) := by
    unfold code_share
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ wp.le
    exact_mod_cast raw
  have s : (2:ℝ)^g*code_share (patchable_codes n m) ≤ T.card*3 := calc
    _ ≤ (2:ℝ)^g*∑ U∈T,code_share (patch_codes (0:Cube m) U u) := by gcongr
    _ = ∑ U∈T, (2:ℝ)^g*code_share (patch_codes (0:Cube m) U u) := mul_sum ..
    _ ≤ ∑ _U∈T,(3:ℝ) := sum_le_sum fun _ hU => patched_target_bound large span lower hU
    _ = _ := by simp
  have count : (T.card:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast Green51SidonThinning.target_count (plant_dim n) (univ:Finset (Cube n))
  have geq : g=d+(2*n+m+3) := by dsimp [g,d];ring
  rw [geq,pow_add,mul_assoc] at s
  apply le_of_mul_le_mul_left (a:=((2:ℝ)^d)) _ (by positivity)
  exact s.trans (mul_le_mul_of_nonneg_right count (by norm_num))

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.can_plant
#print axioms Green51PlantedSumsetFlats.vulnerable
#print axioms Green51PlantedSumsetFlats.patchable_codes
#print axioms Green51PlantedSumsetFlats.flatten_codes
#print axioms Green51PlantedSumsetFlats.flat_union_tail
