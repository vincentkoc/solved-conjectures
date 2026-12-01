import Mathlib

/-! Successor certificates for the distances in Wichmann's ruler.
See Theorem 18 of Saarela and Vanhatalo, A connection between unbordered partial words
and sparse rulers, Electronic Journal of Combinatorics 33 (2026). -/
set_option linter.unnecessarySeqFocus false

namespace SparseRuler.ReflectionBounds

abbrev b (r : ℤ) := 2*r+1
abbrev c (r : ℤ) := 2*r+2
abbrev step (r : ℤ) := 4*r+3
abbrev top (r s : ℤ) := (r+1)*b r+s*step r+(r+1)*c r+r

/-- Each form is the difference between specified marks of the ruler. -/
inductive Span (r s : ℤ) : ℤ → Prop where
  | leftMid (i j : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ j → j ≤ s → Span r s (i*b r+j*step r)
  | midRight (j k : ℤ) : 0 ≤ j → j ≤ s → 0 ≤ k → k ≤ r+1 → Span r s (j*step r+k*c r)
  | across (i k : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ k → k ≤ r+1 → Span r s (i*b r+s*step r+k*c r)
  | midLeftEdge (j e : ℤ) : 0 ≤ j → j ≤ s → 0 ≤ e → e ≤ r → Span r s ((r+1)*b r+j*step r-e)
  | railRightEdge (i v : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ v → v ≤ r → Span r s (i*b r+s*step r+(r+1)*c r+v)
  | midRightEdge (j v : ℤ) : 0 ≤ j → j ≤ s → 0 ≤ v → v ≤ r → Span r s (j*step r+(r+1)*c r+v)
  | rightEdge (k v : ℤ) : 0 ≤ k → k ≤ r+1 → 0 ≤ v → v ≤ r → Span r s (k*c r+v)
  | acrossLeftEdge (k e : ℤ) : 0 ≤ k → k ≤ r+1 → 0 ≤ e → e ≤ r → Span r s ((r+1)*b r+s*step r+k*c r-e)
  | leftEdge (i e : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ e → e ≤ r → Span r s (i*b r-e)

private theorem from_left {r s : ℤ} (hr : 1 ≤ r) (i j : ℤ)
    (hi : 0 ≤ i) (hu : i ≤ r+1) (hj : 0 ≤ j) (hv : j ≤ s) :
    Span r s (i*b r+j*step r+1) := by
  by_cases hz : i=0
  · subst i
    by_cases h : j=0
    · subst j
      convert Span.rightEdge (r:=r) (s:=s) 0 1 (by omega) (by omega) (by omega) (by omega) using 1 <;> ring
    · convert Span.midRight (r:=r) (s:=s) (j-1) 2 (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  by_cases h1 : i=1
  · subst i
    convert Span.midRight (r:=r) (s:=s) j 1 hj hv (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  by_cases h : j=s
  · subst j
    convert Span.across (r:=r) (s:=s) (i-1) 1 (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  convert Span.leftMid (r:=r) (s:=s) (i-2) (j+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring

private theorem from_right {r s : ℤ} (hr : 1 ≤ r) (j k : ℤ)
    (hj : 0 ≤ j) (hv : j ≤ s) (hk : 0 ≤ k) (hu : k ≤ r+1) :
    Span r s (j*step r+k*c r+1) := by
  by_cases h : k=r+1
  · subst k
    exact Span.midRightEdge j 1 hj hv (by omega) (by omega)
  by_cases h : k=r
  · subst k
    convert Span.midLeftEdge (r:=r) (s:=s) j r hj hv (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  by_cases h : j=0
  · subst j
    simpa using Span.rightEdge (r:=r) (s:=s) k 1 hk hu (by omega) (by omega)
  convert Span.midRight (r:=r) (s:=s) (j-1) (k+2) (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring

private theorem from_across {r s : ℤ} (hr : 1 ≤ r) (hs : 0 ≤ s) (i k : ℤ)
    (hi : 0 ≤ i) (hu : i ≤ r+1) (hk : 0 ≤ k) (hv : k ≤ r+1) :
    Span r s (i*b r+s*step r+k*c r+1) := by
  by_cases h : k=r+1
  · subst k
    exact Span.railRightEdge i 1 hi hu (by omega) (by omega)
  by_cases h : i=0
  · subst i
    simpa using from_right hr s k hs (le_refl _) hk hv
  convert Span.across (r:=r) (s:=s) (i-1) (k+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring

private theorem from_rail_edge {r s : ℤ} (_hr : 1 ≤ r) (i v : ℤ)
    (hi : 0 ≤ i) (hu : i ≤ r+1) (hv : 0 ≤ v) (hw : v ≤ r)
    (below : i*b r+s*step r+(r+1)*c r+v < top r s) :
    Span r s (i*b r+s*step r+(r+1)*c r+v+1) := by
  by_cases h : v=r
  · subst v
    have hl : i≠r+1 := by rintro rfl; exact (lt_irrefl _ below)
    convert Span.acrossLeftEdge (r:=r) (s:=s) (i+1) i (by omega) (by omega) hi (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  convert Span.railRightEdge (r:=r) (s:=s) i (v+1) hi hu (by omega) (by omega) using 1 <;> ring

private theorem from_mid_edge {r s : ℤ} (hr : 1 ≤ r) (j v : ℤ)
    (hj : 0 ≤ j) (hu : j ≤ s) (hv : 0 ≤ v) (hw : v ≤ r)
    (below : j*step r+(r+1)*c r+v < top r s) :
    Span r s (j*step r+(r+1)*c r+v+1) := by
  by_cases h : v=r
  · subst v
    by_cases h : j=s
    · subst j
      simpa using from_rail_edge (s:=s) hr 0 r (by omega) (by omega) (by omega) (by omega) (by simpa using below)
    convert Span.leftMid (r:=r) (s:=s) r (j+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
  convert Span.midRightEdge (r:=r) (s:=s) j (v+1) hj hu (by omega) (by omega) using 1 <;> ring

theorem span_succ {r s x : ℤ} (hr : 1 ≤ r) (hs : 0 ≤ s) (w : Span r s x) (below : x < top r s) :
    Span r s (x+1) := by
  cases w with
  | leftMid i j hi hu hj hv => exact from_left hr i j hi hu hj hv
  | midRight j k hj hv hk hu => exact from_right hr j k hj hv hk hu
  | across i k hi hu hk hv => exact from_across hr hs i k hi hu hk hv
  | midLeftEdge j e hj hu he hv =>
    by_cases h : e=0
    · subst e
      simpa using from_left hr (r+1) j (by omega) (by omega) hj hu
    convert Span.midLeftEdge (r:=r) (s:=s) j (e-1) hj hu (by omega) (by omega) using 1 <;> ring
  | railRightEdge i v hi hu hv hw => exact from_rail_edge hr i v hi hu hv hw below
  | midRightEdge j v hj hu hv hw => exact from_mid_edge hr j v hj hu hv hw below
  | rightEdge k v hk hu hv hw =>
    by_cases h : v=r
    · subst v
      by_cases h : k=r+1
      · subst k
        simpa using from_mid_edge (s:=s) hr 0 r (by omega) hs (by omega) (by omega) (by simpa using below)
      convert Span.leftEdge (r:=r) (s:=s) (k+1) (r-k) (by omega) (by omega) (by omega) (by omega) using 1 <;> dsimp [b,c,step] <;> ring
    convert Span.rightEdge (r:=r) (s:=s) k (v+1) hk hu (by omega) (by omega) using 1 <;> ring
  | acrossLeftEdge k e hk hu he hv =>
    by_cases h : e=0
    · subst e
      simpa using from_across hr hs (r+1) k (by omega) (by omega) hk hu
    convert Span.acrossLeftEdge (r:=r) (s:=s) k (e-1) hk hu (by omega) (by omega) using 1 <;> ring
  | leftEdge i e hi hu he hv =>
    by_cases h : e=0
    · subst e
      simpa using from_left hr i 0 hi hu (by omega) hs
    convert Span.leftEdge (r:=r) (s:=s) i (e-1) hi hu (by omega) (by omega) using 1 <;> ring

theorem spans_interval {r s : ℤ} (hr : 1 ≤ r) (hs : 0 ≤ s) (n : ℕ) (hn : (n : ℤ) ≤ top r s) :
    Span r s n := by
  induction n with
  | zero => simpa using Span.leftMid (r:=r) (s:=s) 0 0 (by omega) (by omega) (by omega) hs
  | succ n ih => exact span_succ hr hs (ih (by omega)) (by omega)

#print axioms SparseRuler.ReflectionBounds.span_succ
#print axioms SparseRuler.ReflectionBounds.spans_interval
end SparseRuler.ReflectionBounds
