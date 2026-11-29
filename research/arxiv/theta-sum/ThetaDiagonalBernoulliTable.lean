import ThetaDiagonalRationalCoefficients

/-! Finite rational data for the numerical specialization of the diagonal expansion. -/
namespace Arxiv.«2501.03234».ThetaDiagonalBernoulliTable
open Finset ThetaDiagonalRationalCoefficients

def table (n : ℕ) : ℚ :=
  ([1,1/2,1/6,0,-1/30,0,1/42,0,-1/30,0,5/66,0,-691/2730,0,7/6,0,-3617/510,0,
    43867/798,0,-174611/330] : List ℚ).getD n 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem checked : ∀ n : Fin 21,table n=1-∑ k∈range n,
    ((n:ℕ).choose k:ℚ)/((n:ℕ)-k+1)*table k := by
  decide +kernel

theorem correct (n : ℕ) (hn : n≤20) : bernoulli' n=table n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht := checked ⟨n,by omega⟩
    change table n=1-∑ k∈range n,(n.choose k:ℚ)/(n-k+1)*table k at ht
    rw [ht,bernoulli'_def]
    congr 1
    apply sum_congr rfl;intro k hk
    rw [ih k (mem_range.mp hk) (by have := mem_range.mp hk;omega)]

def tabRatio (r : ℕ) := (-1:ℚ)^(r+2)*2^(2*r+1)*table (2*r+2)/(2*r+2).factorial

theorem tab_eq {r : ℕ} (hr : r<10) : ratio r=tabRatio r := by
  dsimp [ratio,tabRatio]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega),correct _ (by omega)]

#print axioms tab_eq
end Arxiv.«2501.03234».ThetaDiagonalBernoulliTable
