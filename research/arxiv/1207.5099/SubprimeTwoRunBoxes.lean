import SubprimeTwoRunAtoms
import SubprimeTwoRunCorners

/-! Enclosing all selected atoms of an index box by two rational endpoints per axis. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def grid : Axis → Array Atom
  | .t | .s => runAtoms
  | _ => divisorAtoms

def atomAt (i : Axis) (n : ℕ) : Atom :=
  if h : n < (grid i).size then (grid i)[n] else pointAtom ⟨0,1⟩ 0

def TableOrdered (a : Array Atom) : Prop :=
  ∀ j k : Fin a.size, j ≤ k → a[j].lo.value ≤ a[k].lo.value ∧ a[j].hi.value ≤ a[k].hi.value

instance (a : Array Atom) : Decidable (TableOrdered a) := by unfold TableOrdered; infer_instance

theorem tables_ordered (i : Axis) : TableOrdered (grid i) := by
  have ha : TableOrdered runAtoms := by decide +kernel
  have hb : TableOrdered divisorAtoms := by decide +kernel
  cases i <;> assumption

theorem endpoint_den (i : Axis) (n : ℕ) :
    (atomAt i n).lo.den ≠ 0 ∧ (atomAt i n).hi.den ≠ 0 := by
  have ha : ∀ j : Fin runAtoms.size, runAtoms[j].lo.den ≠ 0 ∧ runAtoms[j].hi.den ≠ 0 := by decide +kernel
  have hb : ∀ j : Fin divisorAtoms.size, divisorAtoms[j].lo.den ≠ 0 ∧ divisorAtoms[j].hi.den ≠ 0 := by decide +kernel
  unfold atomAt
  split
  next h => cases i <;> first | exact ha ⟨_,h⟩ | exact hb ⟨_,h⟩
  next => decide

structure Span where
  first : ℕ
  last : ℕ
deriving DecidableEq, Inhabited, Repr

abbrev Box := Axis → Span

def lower (B : Box) (i : Axis) : Fraction := (atomAt i (B i).first).lo
def upper (B : Box) (i : Axis) : Fraction := (atomAt i (B i).last).hi

def Within (j : Axis → ℕ) (B : Box) : Prop :=
  ∀ i, (B i).first ≤ j i ∧ j i ≤ (B i).last

def ValidBox (B : Box) : Prop := ∀ i, (B i).last < (grid i).size

def Fits (j : Axis → ℕ) (X : Axis → ℚ) : Prop :=
  ∀ i, (atomAt i (j i)).lo.value ≤ X i ∧ X i ≤ (atomAt i (j i)).hi.value

theorem enclosing (B : Box) (j : Axis → ℕ) (X : Axis → ℚ) (hv : ValidBox B)
    (hw : Within j B) (hf : Fits j X) (i : Axis) :
    (lower B i).value ≤ X i ∧ X i ≤ (upper B i).value := by
  have hh := hv i
  have hw' := hw i
  have hl := lt_of_le_of_lt (hw'.1.trans hw'.2) (hv i)
  have hm := lt_of_le_of_lt hw'.2 (hv i)
  have ht := tables_ordered i
  have h₁ := ht ⟨_,hl⟩ ⟨_,hm⟩ hw'.1
  have h₂ := ht ⟨_,hm⟩ ⟨_,hv i⟩ hw'.2
  have hf' := hf i
  simpa [lower,upper,atomAt,hl,hm,hv i] using
    (show (grid i)[(B i).first].lo.value ≤ X i ∧ X i ≤ (grid i)[(B i).last].hi.value from
      ⟨h₁.1.trans (by simpa [atomAt,hm] using hf'.1),(by simpa [atomAt,hm] using hf'.2 : X i ≤ (grid i)[j i].hi.value).trans h₂.2⟩)

theorem exclude (z : ℤ) (B : Box) (j : Axis → ℕ) (X : Axis → ℚ) (hv : ValidBox B)
    (hw : Within j B) (hf : Fits j X)
    (ok : corners z (lower B) (upper B) axes (lower B) = true) : chi X ≠ 0 := by
  have h := corners_sound z (lower B) (upper B) (fun i => (endpoint_den i _).1)
    (fun i => (endpoint_den i _).2) axes (lower B) X (fun i => (endpoint_den i _).1)
    (fun i _ => enclosing B j X hv hw hf i) (fun i hi => (hi (mem_axes i)).elim) ok
  intro hχ
  simp [hχ] at h

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.exclude
