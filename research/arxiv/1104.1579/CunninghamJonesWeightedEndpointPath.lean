import CunninghamJonesWeightedReflectionSearch
import CunninghamJonesReflectedFactors

/-! Each low and high prefix of a genuine reflected witness survives the
weighted search whenever the disjoint-orbit energy bound holds. -/
namespace CunninghamChain.CyclicJones.Weighted
open Finset Polynomial CoefficientSlices
open scoped Polynomial

def spent (c : ℤ) (g : ℤ[X]) (j n : ℕ) : ℕ :=
  ∑ i ∈ range n, cost c i (g.coeff i) (g.coeff (j-i))

theorem prefix_survives {c : ℤ} {j d : ℕ} (g : ℤ[X]) (dj : d<j)
    (g0 : g.coeff 0=18) (gj : g.coeff j=19)
    (corr : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j))
    (cap : ∀ n≤d+1, spent c g j n≤116281) : closed c d (initial c)=false := by
  let state (i : ℕ) : State := (low g.coeff i,high j g.coeff i,116281-spent c g j i)
  have follow (i : ℕ) (hi : i<d) : state (i+2)∈children c (state (i+1)) := by
    let n := i+1
    have nj : n<j := by dsimp [n];omega
    have np : 0<n := by dsimp [n];omega
    have len : (low g.coeff n).length=n := by simp [low,CoefficientSlices.slice]
    have rel := congrArg (fun f : ℤ[X] => f.coeff n) corr
    rw [CoefficientSlices.correlation g j n nj.le,JonesReflection.correlation 342 j n nj,
      prefix_relation j n g.coeff np nj.le,g0,gj] at rel
    have step : spent c g j (n+1)=spent c g j n+cost c n (g.coeff n) (g.coeff (j-n)) :=
      sum_range_succ ..
    have ok := cap (n+1) (by dsimp [n];omega)
    have child := child_of_budget (c:=c) (low g.coeff n) (high j g.coeff n) (116281-spent c g j n)
      (g.coeff n) (g.coeff (j-n)) (by rw [len];omega) (by rw [len];push_cast at rel;linarith)
    rw [len] at child
    have budget : 116281-spent c g j (n+1)=116281-spent c g j n-cost c n (g.coeff n) (g.coeff (j-n)) := by omega
    change state (n+1)∈children c (state n)
    simpa only [state,low,high,slice_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,budget] using child
  have chk := open_path (c:=c) (fun i => state (i+1)) (d:=d) follow
  have start : state 1=initial c := by simp [state,initial,low,high,CoefficientSlices.slice,spent,g0,gj,List.range_succ]
  simpa only [Nat.zero_add,start] using chk

#print axioms prefix_survives
end CunninghamChain.CyclicJones.Weighted
