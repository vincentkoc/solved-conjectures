import SubprimeTwoRunTransfer
import SubprimeTwoRunExhaustion

/-! The two-run conjecture of Guy, Khovanova and Salazar for the original subprime Fibonacci step.
A period counts with its stated length, including repeated traversals of a fixed point. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

/-- A positive period has exactly two even entries precisely when it traverses an even fixed point twice. -/
theorem original_two_even (x y L : ℕ) (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (h : Function.IsPeriodicPt step L (x,y)) :
    ((Finset.range L).filter (fun i => Even (((step^[i]) (x,y)).2))).card = 2 ↔
      x=y ∧ Even y ∧ L=2 :=
  two_even_classification classified_root (x,y) ⟨hx,hy⟩ hL h

/-- Conjecture 13 of arXiv:1207.5099: a nonconstant positive cycle cannot have two even terms. -/
theorem no_two_run_cycle (x y L : ℕ) (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (h : Function.IsPeriodicPt step L (x,y)) (hn : ¬ Function.IsFixedPt step (x,y)) :
    ((Finset.range L).filter (fun i => Even (((step^[i]) (x,y)).2))).card ≠ 2 := by
  intro hc
  have hh := ((original_two_even x y L hx hy hL h).mp hc).1
  exact hn (equal_period_fixed (x,y) ⟨hx,hy⟩ hL h hh)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.original_two_even
#print axioms Arxiv.«1207.5099».TwoRun.no_two_run_cycle
