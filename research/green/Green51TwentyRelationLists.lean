import Green51TwentyCodeModels

/-! # The seven systematic generators enumerate every affine relation -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51SystematicChecks Green51TenDimensions
open Green51PairedTypes (directions)
open scoped Pointwise
namespace Green51TwentyCodeModels
local notation "F" => ZMod 2

private theorem generator_zero (k : Fin 21) (i : Fin 7) :
    augmented (site k) (point 20 (generator k i.val)) = 0 := by
  change (∑ j, point 20 (generator k i.val) j • ((1:F),site k j)) = 0
  fin_cases k <;> fin_cases i <;> decide +kernel

private theorem combine_zero (k : Fin 21) (x m : ℕ) (hm : m ≤ 7) :
    augmented (site k) (point 20 (combine k x m)) = 0 := by
  induction m with
  | zero =>
    have zero : point 20 0 = 0 := by funext i; simp [point]
    simp [combine,zero]
  | succ m ih =>
    rw [combine,Green51SystematicChecks.point_xor,map_add,ih (by omega),add_zero]
    split
    · exact generator_zero k ⟨m,by omega⟩
    · have zero : point 20 0 = 0 := by funext i; simp [point]
      rw [zero,map_zero]

private theorem row_bits (k : Fin 21) : ∀ j : Fin 128,
    row k j < 2^20 ∧ row k j / 8192 = j.val := by
  fin_cases k <;> decide +kernel

noncomputable def code (k : Fin 21) : Fin 128 ≃ (augmented (site k)).ker := by
  classical
  apply Green51RelationTables.enumerate (site k) (fun j => point 20 (row k j))
  · intro i j eq
    have bits := decode_injective ((row_bits k i).1) ((row_bits k j).1) eq
    apply Fin.ext
    rw [←(row_bits k i).2,←(row_bits k j).2,bits]
  · intro j
    exact combine_zero k j.val 7 (by decide)
  · have r := Green51SixteenOrbits.augmented_rank (0:Fin 20) (site k)
    change Module.finrank F (augmented (site k)).range = 1 + Module.finrank F (directions (labelSet k)) at r
    rw [rank] at r
    have t := (augmented (site k)).finrank_range_add_finrank_ker
    rw [show Module.finrank F (Cube 20)=20 by simp [Cube],r] at t
    have dim : Module.finrank F (augmented (site k)).ker=7 := by omega
    rw [Fintype.card_fin,Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
    decide

theorem code_apply (k : Fin 21) (i : Fin 128) :
    ((code k) i).val = point 20 (row k i) := rfl

/-- The short bit-table test classifies the existence of a three-space on these
twenty-point sets. -/
theorem affine_iff (k : Fin 21) :
    (∃ p,FlatAt (labelSet k) p) ↔
    ∃ j : Fin 128, bitCount (row k j) 20 = 16 ∧
      16 ≤ (univ.filter (fun i : Fin 128 => row k i &&& row k j = row k i)).card := by
  have h := Green51RelationTables.affine_iff (site k) (injective_site k) (by decide) (no_linear k) (code k)
  simp only [code_apply,point_weight,support_inclusion (row_bits k _).1] at h
  exact h

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.code
#print axioms Green51TwentyCodeModels.code_apply
#print axioms Green51TwentyCodeModels.affine_iff
