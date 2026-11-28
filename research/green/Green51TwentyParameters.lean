import Green51TwentyRelationLists
import Green51TwentyExtremizers

/-! # Parameters of the twenty-one full-length even code presentations -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51SystematicChecks
open Green51TwentyExtremizers
namespace Green51TwentyCodeModels
local notation "F" => ZMod 2

private theorem row_parameters (k : Fin 21) :
    (∀ u : Fin 128, 2 ∣ bitCount (row k u) 20 ∧
      (row k u = 0 ∨ 8 ≤ bitCount (row k u) 20)) ∧
    (∃ u : Fin 128, bitCount (row k u) 20 = 8) ∧
    (∀ i : Fin 20, ∃ u : Fin 128, (row k u).testBit i.val = true) := by
  fin_cases k <;> decide +kernel

theorem optimal (k : Fin 21) : Optimal (augmented (site k)).ker := by
  classical
  obtain ⟨all,⟨u,hu⟩,active⟩ := row_parameters k
  have sz := Fintype.card_congr (code k)
  rw [Fintype.card_fin,Module.card_eq_pow_finrank (K:=F),ZMod.card] at sz
  refine ⟨Nat.pow_right_injective (by decide : 2≤2) (show
    2^Module.finrank F (augmented (site k)).ker=2^7 from sz.symm),?_,?_,?_,?_⟩
  · intro z
    obtain ⟨i,rfl⟩ := (code k).surjective z
    simpa only [code_apply,point_weight] using (all i).1
  · intro z nz
    obtain ⟨i,rfl⟩ := (code k).surjective z
    rw [code_apply,point_weight]
    apply (all i).2.resolve_left
    intro zero
    apply nz
    apply Subtype.ext
    rw [code_apply,zero]
    funext j
    simp [point]
  · exact ⟨code k u,by simpa only [code_apply,point_weight] using hu⟩
  · intro i
    obtain ⟨j,hj⟩ := active i
    refine ⟨code k j,?_⟩
    simp [code_apply,point,hj]

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.optimal
