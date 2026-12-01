import SubprimeThreeRunTemplate
import SubprimeTwoRunLabels

/-! Branch on the least remaining node divisor, breaking ties by its position. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

def fill (u : List Slot) (d : Divisors) (v : ℕ) : Divisors :=
  fun i => if i ∈ u then v else d i

def key (i : Slot) (v : ℕ) := 6*v+i.val

def lowerDen (k : ℕ) := max 1 (k/6)

def widen (f : ℕ → ℤ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel+1, n => if f n < 0 then n else widen f fuel (2*n)

def bisect (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then lo else
      let mid := (lo+hi)/2
      if f mid < 0 then bisect f fuel lo mid else bisect f fuel mid hi

def cutoff (f : ℕ → ℤ) : ℕ := bisect f 32 0 (widen f 30 2)

/-- With one free divisor the score is affine. The search verifies both integer endpoints
even when this estimate is used for a template with repeated slots. -/
def candidateCutoff (one : Bool) (f : ℕ → ℤ) : ℕ :=
  if one then (f 1-f 0).toNat / (-f 0).toNat else cutoff f

def allowed (v : ℕ) : Bool := decide (v=1 ∨ v.Prime ∧ v≠2)

def verify (t : Template) (ok : Divisors → Bool) : ℕ → List Slot → Divisors → ℕ → Bool
  | 0, u, d, _ => u.isEmpty && ok d
  | _+1, [], d, _ => ok d
  | fuel+1, j::js, d, k =>
    let u := j::js
    let f v := evalScore t (fill u d v)
    if 0 ≤ f 0 ∨ f (lowerDen k) < 0 then true else
      let B := candidateCutoff js.isEmpty f
      if 0 ≤ f (B+1) then false else
        if js.isEmpty then
          (B ≤ 1 || 0 < f (B-1)) && (f B != 0 || ok (fill u d B))
        else
          u.all fun i => (List.range B).all fun v =>
            if allowed (v+1) && decide (k ≤ key i (v+1)) then
              verify t ok fuel (u.filter (· ≠ i)) (Function.update d i (v+1)) (key i (v+1))
            else true

theorem same_fill {u : List Slot} {seed d : Divisors} (fixed : ∀ i, i ∉ u → seed i = d i)
    {v : ℕ} (same : ∀ i ∈ u, d i = v) : fill u seed v = d := by
  funext i
  by_cases h : i ∈ u <;> simp [fill,h]
  · exact (same i h).symm
  · exact fixed i h

theorem ceiling_nonneg {t : Template} {u : List Slot} {seed d : Divisors}
    (fixed : ∀ i, i ∉ u → seed i = d i) (z : evalScore t d = 0) (pos : ∀ i, 0 < d i)
    {v : ℕ} (hv : 0 < v) (hmin : ∀ i ∈ u, v ≤ d i) :
    0 ≤ evalScore t (fill u seed v) := by
  apply score_upper z
  intro i
  by_cases hi : i ∈ u
  · exact Or.inr (by simpa [fill,hi] using And.intro hv (hmin i hi))
  · exact Or.inr (by simp [fill,hi,fixed i hi,pos i])

theorem floor_nonpos {t : Template} {u : List Slot} {seed d : Divisors}
    (fixed : ∀ i, i ∉ u → seed i = d i) (z : evalScore t d = 0) (pos : ∀ i, 0 < d i)
    {v : ℕ} (hmax : ∀ i ∈ u, d i ≤ v) : evalScore t (fill u seed v) ≤ 0 := by
  apply score_lower z
  intro i
  by_cases hi : i ∈ u
  · exact Or.inr (by simpa [fill,hi] using And.intro (pos i) (hmax i hi))
  · exact Or.inr (by simp [fill,hi,fixed i hi,pos i])

theorem zero_strict {t : Template} {u : List Slot} {seed d : Divisors}
    (fixed : ∀ i, i ∉ u → seed i = d i) (z : evalScore t d = 0) (pos : ∀ i, 0 < d i)
    (ht : 2 ≤ t.length) (j : Slot) (hj : j ∈ u) (seen : some j ∈ t) :
    evalScore t (fill u seed 0) < 0 := by
  apply score_strict_lower ht z _ pos seen (by simp [fill,hj])
  intro i
  by_cases hi : i ∈ u
  · exact Or.inl (by simp [fill,hi])
  · exact Or.inr (by simp [fill,hi,fixed i hi,pos i])

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.ceiling_nonneg
#print axioms Arxiv.«1207.5099».ThreeRun.floor_nonpos
#print axioms Arxiv.«1207.5099».ThreeRun.zero_strict
