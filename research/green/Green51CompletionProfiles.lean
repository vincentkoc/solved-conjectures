import Green51CompletionTypes
import Green51NineteenRowsA
import Green51NineteenRowsB
import Green51NineteenRowsC
import Green51NineteenRowsD

/-! # Completion counts and parent orbit lists for all nineteen-point frames -/

open Finset Green51FrameMaps Green51FrameCatalogue Green51FrameRows Green51CompletionRows
namespace Green51CompletionModels

def profiles : Fin 23 → Finset (Fin 21) := ![∅,
  ∅,
  ∅,
  ∅,
  ∅,
  {6,14,19},
  ∅,
  {7,10},
  {6,7,19},
  {6,7},
  {10,14,19},
  {10,19},
  ∅,
  ∅,
  ∅,
  {7,10,11,12},
  {7,12},
  {7,8,9,12},
  {7,9,11},
  {9,12},
  {11},
  {9},
  {8,9}]

theorem table (i : Fin 23) :
    completions (model i)=sites (additions i) ∧ parents (model i)=profiles i ∧ (model i).card=19 := by
  fin_cases i
  · exact ⟨completions0,(types_from_row 0 Green51Frame20.evidence0).trans (by decide +kernel),
      model_card 0 Green51Frame20.evidence0⟩
  · exact ⟨completions1,(types_from_row 1 Green51Frame20.evidence1).trans (by decide +kernel),
      model_card 1 Green51Frame20.evidence1⟩
  · exact ⟨completions2,(types_from_row 2 Green51Frame20.evidence2).trans (by decide +kernel),
      model_card 2 Green51Frame20.evidence2⟩
  · exact ⟨completions3,(types_from_row 3 Green51Frame20.evidence3).trans (by decide +kernel),
      model_card 3 Green51Frame20.evidence3⟩
  · exact ⟨completions4,(types_from_row 4 Green51Frame20.evidence4).trans (by decide +kernel),
      model_card 4 Green51Frame20.evidence4⟩
  · exact ⟨completions5,(types_from_row 5 Green51Frame20.evidence5).trans (by decide +kernel),
      model_card 5 Green51Frame20.evidence5⟩
  · exact ⟨completions6,(types_from_row 6 Green51Frame20.evidence6).trans (by decide +kernel),
      model_card 6 Green51Frame20.evidence6⟩
  · exact ⟨completions7,(types_from_row 7 Green51Frame20.evidence7).trans (by decide +kernel),
      model_card 7 Green51Frame20.evidence7⟩
  · exact ⟨completions8,(types_from_row 8 Green51Frame20.evidence8).trans (by decide +kernel),
      model_card 8 Green51Frame20.evidence8⟩
  · exact ⟨completions9,(types_from_row 9 Green51Frame20.evidence9).trans (by decide +kernel),
      model_card 9 Green51Frame20.evidence9⟩
  · exact ⟨completions10,(types_from_row 10 Green51Frame20.evidence10).trans (by decide +kernel),
      model_card 10 Green51Frame20.evidence10⟩
  · exact ⟨completions11,(types_from_row 11 Green51Frame20.evidence11).trans (by decide +kernel),
      model_card 11 Green51Frame20.evidence11⟩
  · exact ⟨completions12,(types_from_row 12 Green51Frame20.evidence12).trans (by decide +kernel),
      model_card 12 Green51Frame20.evidence12⟩
  · exact ⟨completions13,(types_from_row 13 Green51Frame20.evidence13).trans (by decide +kernel),
      model_card 13 Green51Frame20.evidence13⟩
  · exact ⟨completions14,(types_from_row 14 Green51Frame20.evidence14).trans (by decide +kernel),
      model_card 14 Green51Frame20.evidence14⟩
  · exact ⟨completions15,(types_from_row 15 Green51Frame20.evidence15).trans (by decide +kernel),
      model_card 15 Green51Frame20.evidence15⟩
  · exact ⟨completions16,(types_from_row 16 Green51Frame20.evidence16).trans (by decide +kernel),
      model_card 16 Green51Frame20.evidence16⟩
  · exact ⟨completions17,(types_from_row 17 Green51Frame20.evidence17).trans (by decide +kernel),
      model_card 17 Green51Frame20.evidence17⟩
  · exact ⟨completions18,(types_from_row 18 Green51Frame20.evidence18).trans (by decide +kernel),
      model_card 18 Green51Frame20.evidence18⟩
  · exact ⟨completions19,(types_from_row 19 Green51Frame20.evidence19).trans (by decide +kernel),
      model_card 19 Green51Frame20.evidence19⟩
  · exact ⟨completions20,(types_from_row 20 Green51Frame20.evidence20).trans (by decide +kernel),
      model_card 20 Green51Frame20.evidence20⟩
  · exact ⟨completions21,(types_from_row 21 Green51Frame20.evidence21).trans (by decide +kernel),
      model_card 21 Green51Frame20.evidence21⟩
  · exact ⟨completions22,(types_from_row 22 Green51Frame20.evidence22).trans (by decide +kernel),
      model_card 22 Green51Frame20.evidence22⟩

theorem number (i : Fin 23) : (completions (model i)).card=counts i := by
  rw [(table i).1,counts_eq]

end Green51CompletionModels
#print axioms Green51CompletionModels.table
#print axioms Green51CompletionModels.number
