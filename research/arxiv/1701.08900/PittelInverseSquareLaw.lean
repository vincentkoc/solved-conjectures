import PittelRankPolynomialScaling
import PittelOriginalRectangularMoments

/-! The first possible deviation in the fixed-firm law occurs at inverse-square order. -/

set_option pp.fullNames true
open Finset Filter MeasureTheory StableMarriage.Unbalanced
open scoped Topology

namespace Arxiv.«1701.08900».RankPatterns

theorem centered_avg {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (t : ℝ) :
    avg (fun x => f x-t)=avg f-t := by
  simp only [avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div]
  have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem normalized_identity {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    let d := n^2-2
    let c := fun k => coefficient n k (fun j => f j-f 1)
    ∀ᶠ m : ℕ in atTop,
      ((∑ k ∈ range (d+1), (m.choose k:ℝ)*c k)/(m:ℝ)^d) /
        ((m.descFactorial n:ℝ)/(m:ℝ)^n)^n =
      (m:ℝ)^2*((∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-f 1) := by
  let d := n^2-2
  let g := fun j => f j-f 1
  have hd : n^2=d+2 := by dsimp [d]; have := Nat.mul_le_mul hn hn; rw [pow_two];omega
  have top (k : ℕ) (hk : d<k) : coefficient n k g=0 := by
    apply coefficient_vanish hn (by omega)
    exact sub_self _
  let c := fun k => coefficient n k g
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [uniform_integral,←centered_avg _ (f 1)]
  change ((∑ k ∈ range (d+1), (m.choose k:ℝ)*c k)/(m:ℝ)^d)/((m.descFactorial n:ℝ)/(m:ℝ)^n)^n =
    (m:ℝ)^2*avg (fun p : Profile n m => g (numStableMatchings p))
  rw [histogram hm]
  have trunc : (∑ k ∈ range (n^2+1), (m.choose k:ℝ)*coefficient n k g) =
      ∑ k ∈ range (d+1), (m.choose k:ℝ)*c k := by
    apply sum_congr_of_eq_on_inter
    · intro k _ hk
      rw [top k (by simpa using hk),mul_zero]
    · intro k hk hk'
      simp only [mem_range,not_lt] at hk hk'
      omega
    · intros; rfl
  rw [trunc]
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [div_pow,←pow_mul,←pow_two n,hd,pow_add]
  field_simp

theorem second_order {n : ℕ} (hn : 2≤n) (f : ℕ → ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 *
      ((∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-f 1))
      atTop (𝓝 (coefficient n (n^2-2) (fun j => f j-f 1)/(n^2-2).factorial)) := by
  let d := n^2-2
  let g := fun j => f j-f 1
  have den := (scaled_desc n).pow n
  simp only [one_pow] at den
  let c := fun k => coefficient n k g
  have L := (scaled_polynomial d c).div den (by norm_num)
  rw [div_one] at L
  exact L.congr' (normalized_identity hn f)

#print axioms Arxiv.«1701.08900».RankPatterns.second_order

end Arxiv.«1701.08900».RankPatterns
