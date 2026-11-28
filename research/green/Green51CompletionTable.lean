import Green51CompletionRows
import Green51CompletionModels
import Green51FrameRowEvidence

/-! # Reading completion coordinates from the final extension table -/

open Finset Green50Downsets Green51FrameRows Green51FrameMaps Green51FrameCatalogue
open Green51FrameTables Green51CompletionRows Green51ExtensionBits Green51FrameObstructions
open Green51SystematicChecks Green51TwentyLabelCount Green51TwentyCodeModels
open Green51EffectiveTwenty Green51FrameIdentification Green51TenDimensions
namespace Green51CompletionModels

def terminal (d : ℕ) : Bool := decide (d∈([8,9,10,14,15,18,19,20,21] : List ℕ))

theorem terminal_iff (i : ℕ) (hi : i<(models 7).length) :
    Extremal (sites (labels ((models 7).getD i []))) ↔ terminal i=true := by
  have n : (models 7).length=22 := by decide
  let j : Fin 22 := ⟨i,by omega⟩
  change Extremal (sites (labels ((models 7).getD j.val []))) ↔ terminal j.val=true
  cases j using Fin.cases with
  | zero => exact ⟨fun h => (h.2 omitted).elim,fun h => False.elim ((by decide : terminal 0 ≠ true) h)⟩
  | succ j =>
    change Extremal (sites (labels ((models 7).getD (j.val+1) []))) ↔ terminal j.succ.val=true
    rw [extremal_iff (terminal_orbit j)]
    have good (k : Fin 21) : Extremal (labelSet k) ↔ k∈surviving := by
      refine ⟨fun h => (avoids k).mp h.2,fun h => ⟨?_,(avoids k).mpr h⟩⟩
      simp [labelSet,card_image_of_injective _ (injective_site _)]
    rw [good]
    exact (show ∀ j : Fin 21, destination j ∈ surviving ↔ terminal j.succ.val=true by decide +kernel) j

theorem from_row (i : Fin 23) (r : Evidence (extra i) (models 7))
    (yes : traced (extra i) r.gens r.roots r.tape terminal=bits (additions i))
    (all : (bits (forbidden (labels (extra i))) ||| bits (additions i)) |||
      traced (extra i) r.gens r.roots r.tape (fun j => !(terminal j)) = 2^4096-1) :
    completions (model i)=sites (additions i) := by
  have unique := r.distinct.map_on (fun x hx y hy eq => decode_injective (n:=12)
    (of_decide_eq_true (List.all_eq_true.mp r.bounded x hx))
    (of_decide_eq_true (List.all_eq_true.mp r.bounded y hy)) eq)
  have len := (show ∀ i : Fin 23,(labels (extra i)).length=19 by decide +kernel) i
  have card := (List.toFinset_card_of_nodup unique).trans ((List.length_map ..).trans len)
  exact read r.gens r.roots r.tape terminal (additions i) terminal_iff r.auto r.images
    unique card yes all

end Green51CompletionModels
#print axioms Green51CompletionModels.terminal_iff
#print axioms Green51CompletionModels.from_row
