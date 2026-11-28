import Green51WordAction
import Green51IncidenceRefinement

/-! # Verifying colour refinements on the site–relation incidence graph -/
open Finset Green51TwentyCodeModels Green51SiteStabilizer Green51IncidenceRefinement
namespace Green51StabilizerColors

abbrev Point := Fin 20
abbrev Word := Fin 128
abbrev G (k : Fin 21) := group (site k)

def digit (width packed i : ℕ) := (packed >>> (width*i)) % 2^width
def color (c : ℕ) (i : Point) := digit 6 c i.val
def wordColor (c : ℕ) (w : Word) := digit 8 c w.val
def edge (table : ℕ) (i : Point) (w : Word) := (digit 20 table w.val).testBit i.val

def Stable (k : Fin 21) (anchors : Finset Point) (c : ℕ) : Prop :=
  ∀ g : G k, (∀ i∈anchors,g.val i=i) → ∀ i,color c (g.val i)=color c i

theorem initial {k : Fin 21} {anchors : Finset Point} {c : ℕ}
    (zero : ∀ i : Point,i∉anchors → color c i=0) : Stable k anchors c := by
  intro g fixes i
  by_cases h : i∈anchors
  · rw [fixes i h]
  · have absent : g.val i∉anchors := by
      intro hi
      have eq := g.val.injective (fixes _ hi)
      exact h (eq ▸ hi)
    rw [zero _ absent,zero _ h]

structure Round where
  wordMod : ℕ
  pointMod : ℕ
  words : ℕ
  points : ℕ

abbrev TableOK (k : Fin 21) (table : ℕ) := ∀ w : Word,row k w=digit 20 table w.val

abbrev WordOK (table c : ℕ) (r : Round) := ∀ w : Word, wordColor r.words w =
  (weight (fun w i => edge table i w) (color c) w % r.wordMod) % 251

abbrev PointOK (table c : ℕ) (r : Round) := ∀ i : Point, color r.points i =
  ((64 * weight (edge table) (wordColor r.words) i + color c i) % r.pointMod) % 61

/-- Each numerical refinement preserves every symmetry fixing the selected sites. -/
theorem advance {k : Fin 21} {s : Finset Point} {table c : ℕ} (r : Round)
    (correct : TableOK k table) (base : Stable k s c)
    (words : WordOK table c r) (points : PointOK table c r) : Stable k s r.points := by
  intro g fixes i
  obtain ⟨τ,hτ⟩ := acts k g
  have same (a : Point) (w : Word) : edge table (g.val a) (τ w)=edge table a w := by
    simpa only [incident,correct,edge] using hτ a w
  let f : ℕ → ℕ := fun x => (x % r.wordMod) % 251
  let h : ℕ → ℕ → ℕ := fun a x => ((64*x+a) % r.pointMod) % 61
  have wval : wordColor r.words = (fun w => f (weight (fun j a => edge table a j) (color c) w)) :=
    funext words
  have pval : color r.points = refine (edge table) f h (color c) := by
    funext a
    unfold refine
    rw [←wval]
    exact points a
  rw [pval]
  exact refine_fixed _ _ _ _ _ _ same (base g fixes) i
end Green51StabilizerColors
#print axioms Green51StabilizerColors.initial
#print axioms Green51StabilizerColors.advance
