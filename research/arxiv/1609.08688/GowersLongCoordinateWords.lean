import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort

/-! # Ordered words and their three coordinate projections -/

namespace Arxiv.«1609.08688».TypeClasses

/-- Coordinate word read from an ordered alphabet of triples. -/
def projection {α β : Type*} {k : ℕ} (t : α → Fin 3 → β) (j : Fin 3)
    (w : Lex (Fin k → α)) : Lex (Fin k → β) :=
  toLex fun i => t (ofLex w i) j

/-- At the first difference between two words, two coordinate words increase. -/
theorem words_increasing {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    {t : α → Fin 3 → β} (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    {v w : Lex (Fin k → α)} (h : v < w) :
    lt₂ (fun j => projection t j v) (fun j => projection t j w) := by
  obtain ⟨i, same, hi⟩ := h
  obtain ⟨a,b,hab,ha,hb⟩ := ht _ _ hi
  have earlier (c : Fin 3) (j : Fin k) (hj : j < i) :
      t (ofLex v j) c = t (ofLex w j) c := congrArg (fun x => t x c) (same j hj)
  exact ⟨a,b,hab,⟨i,earlier a,ha⟩,⟨i,earlier b,hb⟩⟩

/-- The actual ordered ranks of the projected coordinate words, restricted to the selected family. -/
noncomputable def compressed {α β : Type*} [LinearOrder β] {k : ℕ}
    (t : α → Fin 3 → β) (W : Finset (Lex (Fin k → α))) (w : W) (j : Fin 3) :
    Fin (W.image (projection t j)).card :=
  ((W.image (projection t j)).orderIsoOfFin rfl).symm
    ⟨projection t j w.val, Finset.mem_image_of_mem _ w.property⟩

theorem compressed_increasing {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    {t : α → Fin 3 → β} (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    {W : Finset (Lex (Fin k → α))} {v w : W} (h : v < w) :
    ∃ a b : Fin 3, a≠b ∧ compressed t W v a < compressed t W w a ∧
      compressed t W v b < compressed t W w b := by
  obtain ⟨a,b,hab,ha,hb⟩ := words_increasing ht (show v.val < w.val from h)
  exact ⟨a,b,hab,((W.image (projection t a)).orderIsoOfFin rfl).symm.strictMono ha,
    ((W.image (projection t b)).orderIsoOfFin rfl).symm.strictMono hb⟩

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.words_increasing
#print axioms Arxiv.«1609.08688».TypeClasses.compressed_increasing
