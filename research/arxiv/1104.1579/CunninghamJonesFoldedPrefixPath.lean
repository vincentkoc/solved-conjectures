import CunninghamJonesFoldedPrefixSearch
import CunninghamJonesReflectedFactors

/-! A genuine factorization survives every admitted compressed search. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open Finset Polynomial CoefficientSlices
open scoped Polynomial

theorem survives {D s w : ℕ} {C : ℤ} {j d : ℕ} (pos : 0<D) (sd : s∣D)
    (g : ℤ[X]) (dj : d<j) (width : 2*(d+1)≤w)
    (g0 : g.coeff 0=18) (gj : g.coeff j=19)
    (corr : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j))
    (win : Window D w C g j) : kills D s C (d+1)=false := by
  have cap (n : ℕ) (hn : n≤d+1) : spent D s C g j n≤116281 :=
    win.budget s sd n (by omega)
  let state (i : ℕ) : State := (low g.coeff i,high j g.coeff i,116281-spent D s C g j i)
  have follow (i : ℕ) (hi : i<d) : state (i+2)∈children D s C (state (i+1)) := by
    let n := i+1
    have nj : n<j := by dsimp [n];omega
    have np : 0<n := by dsimp [n];omega
    have len : (low g.coeff n).length=n := by simp [low,CoefficientSlices.slice]
    have rel := congrArg (fun f : ℤ[X] => f.coeff n) corr
    rw [CoefficientSlices.correlation g j n nj.le,JonesReflection.correlation 342 j n nj,
      prefix_relation j n g.coeff np nj.le,g0,gj] at rel
    have step : spent D s C g j (n+1)=spent D s C g j n+cost D s C n (g.coeff n) (g.coeff (j-n)) :=
      sum_range_succ ..
    have ok := cap (n+1) (by dsimp [n];omega)
    have child := child_mem (D:=D) (s:=s) (C:=C) pos (low g.coeff n) (high j g.coeff n)
      (116281-spent D s C g j n) (g.coeff n) (g.coeff (j-n))
      (by rw [len];exact win.left n nj.le) (by rw [len];exact win.right n nj.le)
      (by rw [len];omega) (by rw [len];push_cast at rel;linarith)
    rw [len] at child
    have budget : 116281-spent D s C g j (n+1)=116281-spent D s C g j n-cost D s C n (g.coeff n) (g.coeff (j-n)) := by omega
    change state (n+1)∈children D s C (state n)
    simpa only [state,low,high,slice_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,budget] using child
  have chk := open_path (D:=D) (s:=s) (C:=C) (fun i => state (i+1)) (d:=d) follow
  have start : state 1=([18],[19],116281-cost D s C 0 18 19) := by
    simp [state,low,high,CoefficientSlices.slice,spent,g0,gj,List.range_succ]
  have left : within D C 0 18 := by simpa [within,g0] using win.left 0 (Nat.zero_le _)
  have right : within D C (-1) 19 := by simpa [within,gj] using win.right 0 (Nat.zero_le _)
  have beginCost : cost D s C 0 18 19≤116281 := by simpa [spent,g0,gj] using cap 1 (by omega)
  simpa only [kills,if_pos (show within D C 0 18 ∧ within D C (-1) 19 ∧ cost D s C 0 18 19≤116281
    from ⟨left,right,beginCost⟩),Nat.add_sub_cancel,Nat.zero_add,start] using chk

#print axioms survives
end CunninghamChain.CyclicJones.SmoothFold
