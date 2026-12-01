import SubprimeTwoRunLabels
import SubprimeTwoRunFourCorners

/-! Checking an explicit rectangle partition for the two-run characteristic. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def Classified (B : Box) : Prop :=
  ∀ j X, ValidBox B → Within j B → Fits j X → chi X = 0 → allowedTags (indexTags j) = true

theorem partition (B : Box) (i : Axis) (k : ℕ) (hk : k ≤ (B i).last)
    (hl : Classified (lowerHalf B i k)) (hu : Classified (upperHalf B i k)) : Classified B := by
  intro j X hb hw hf hχ
  by_cases hle : j i ≤ k
  · apply hl j X _ _ hf hχ
    · intro a
      by_cases ha : a=i
      · subst a; simpa [lowerHalf] using hk.trans_lt (hb i)
      · simpa [lowerHalf,Function.update,ha] using hb a
    · intro a
      by_cases ha : a=i
      · subst a; simpa [lowerHalf] using And.intro (hw i).1 hle
      · simpa [lowerHalf,Function.update,ha] using hw a
  · apply hu j X _ _ hf hχ
    · intro a
      by_cases ha : a=i
      · subst a; simpa [upperHalf] using hb i
      · simpa [upperHalf,Function.update,ha] using hb a
    · intro a
      by_cases ha : a=i
      · subst a; simpa [upperHalf] using And.intro (show k+1 ≤ j i by omega) (hw i).2
      · simpa [upperHalf,Function.update,ha] using hw a

structure Rectangle where
  t : Span
  s : Span
  p : Span
  q : Span
  u : Span
  v : Span
deriving Repr

def Rectangle.box (r : Rectangle) : Box := six r.t r.s r.p r.q r.u r.v

def Rectangle.replace (r : Rectangle) (i : Axis) (a : Span) : Rectangle :=
  match i with
  | .t => {r with t:=a} | .s => {r with s:=a} | .p => {r with p:=a}
  | .q => {r with q:=a} | .u => {r with u:=a} | .v => {r with v:=a}

theorem Rectangle.replace_box (r : Rectangle) (i : Axis) (a : Span) :
    (r.replace i a).box = Function.update r.box i a := by
  funext j
  cases i <;> cases j <;> rfl

def Rectangle.left (r : Rectangle) (i : Axis) (k : ℕ) : Rectangle :=
  r.replace i ⟨(r.box i).first,k⟩

def Rectangle.right (r : Rectangle) (i : Axis) (k : ℕ) : Rectangle :=
  r.replace i ⟨k+1,(r.box i).last⟩

theorem rectangle_partition (r : Rectangle) (i : Axis) (k : ℕ) (hk : k ≤ (r.box i).last)
    (hl : Classified (r.left i k).box) (hu : Classified (r.right i k).box) : Classified r.box := by
  rw [Rectangle.left,Rectangle.replace_box] at hl
  rw [Rectangle.right,Rectangle.replace_box] at hu
  exact partition r.box i k hk hl hu

inductive Plan where
  | fail | positive | negative | single
  | split (axis : Axis) (cut : ℕ) (left right : Plan)
deriving Inhabited

def Plan.check : Plan → Rectangle → Bool
  | .fail, _ => false
  | .positive, r => runCorners 1 r.box (upper r.box)
  | .negative, r => runCorners (-1) r.box (lower r.box)
  | .single, r => oneCell r.box && allowedTags (indexTags (firstIndex r.box))
  | .split i k l u, r =>
    decide (k ≤ (r.box i).last) && l.check (r.left i k) && u.check (r.right i k)

theorem Plan.sound (p : Plan) (r : Rectangle) (h : p.check r = true) : Classified r.box := by
  induction p generalizing r with
  | fail => contradiction
  | positive | negative =>
    intro j X hb hw hf hχ
    apply False.elim (four_corner_exclusion r.box j X hb hw hf _ hχ)
    first | exact Or.inl h | exact Or.inr h
  | single =>
    intro j X hb hw hf hχ
    obtain ⟨hs,hg⟩ : oneCell r.box = true ∧ _ := by simpa only [check,Bool.and_eq_true] using h
    have he : j = firstIndex r.box := by
      funext i
      have hh := eq_of_beq ((List.all_eq_true.mp hs) i (mem_axes i))
      obtain ⟨lo,hi⟩ := hw i
      change j i = (r.box i).first
      omega
    rwa [he]
  | split i k l u il iu =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact rectangle_partition r i k h.1.1 (il _ h.1.2) (iu _ h.2)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.Plan.sound
