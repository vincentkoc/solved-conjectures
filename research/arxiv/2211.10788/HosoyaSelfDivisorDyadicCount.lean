import HosoyaSmoothDyadicCutoff
import HosoyaIndexGcdTail

/-! Indices whose large prime factors all divide the corresponding upper Hosoya term. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real IndexDivisors
noncomputable section

/-- A large prime factor of the index which misses the value is absent at these indices. -/
def exceptionalIndices (Y X : ℕ) := (Icc 1 X).filter fun n =>
  ∀ p ∈ n.primeFactors,Y ≤ p → p ∣ lucasFibonacciSum n

theorem count_exceptional_dyadic {k X : ℕ} (base : 6 ≤ k) (large : 2^((2*k)*(2*k)) ≤ X) :
    ((exceptionalIndices (2^(2*k)) X).card:ℝ) ≤
      X/(2:ℝ)^(2*k)*(smoothEuler (2^(2*k)))^8 + 13*X/(6*(2:ℝ)^k) +
      (X/(2:ℝ)^k+1) + 8*((2:ℝ)^k)^2 := by
  let K := 2^k
  let Y := 2^(2*k)
  let S := (Icc 1 X).filter fun n => n ∈ (Y+1).smoothNumbers
  have eq : K^2=Y := by dsimp [K,Y];rw [←pow_mul,Nat.mul_comm]
  have sub : exceptionalIndices Y X ⊆ S ∪ largeCommon K X := by
    intro n hn
    obtain ⟨nx,all⟩ := mem_filter.mp hn
    by_cases smooth : n∈(Y+1).smoothNumbers
    · exact mem_union_left _ (mem_filter.mpr ⟨nx,smooth⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨nx,?_⟩
      have miss := mt Nat.mem_smoothNumbers'.mpr smooth
      push Not at miss
      obtain ⟨p,pr,pn,hi⟩ := miss
      have mem := pr.mem_primeFactors pn (by have := (mem_Icc.mp nx).1;omega)
      have high : Y≤p := by omega
      exact ⟨p,mem,eq ▸ high,all p mem high⟩
  have size := (card_le_card sub).trans (card_union_le ..)
  have smooth := smooth_card_dyadic (by omega : 2 ≤ 2*k) large S
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  have kp : 0<K := by dsimp [K];positivity
  have cut : X ≤ (X/K+1)*K := by have h := Nat.mod_add_div X K; have := Nat.mod_lt X kp; rw [Nat.add_mul,one_mul,Nat.mul_comm (X/K) K];omega
  have small := large_common_tail (K:=K) (by exact Nat.pow_le_pow_right (by decide : 0<2) base)
    X (X/K+1) K cut
  have fract := Nat.cast_div_le (α:=ℝ) (m:=X) (n:=K)
  push_cast at small
  have castsize : ((exceptionalIndices Y X).card:ℝ)≤S.card+((largeCommon K X).card:ℝ) := by exact_mod_cast size
  change ((exceptionalIndices Y X).card:ℝ) ≤ _
  dsimp only [Y,K] at *
  push_cast at small fract
  linarith only [castsize,small,fract,smooth]

#print axioms count_exceptional_dyadic
end
end Arxiv.«2211.10788».SelfDivisorCounts
