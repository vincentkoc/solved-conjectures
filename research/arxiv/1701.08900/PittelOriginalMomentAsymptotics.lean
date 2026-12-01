import PittelSingleSwitchSupport
import PittelSharpMultiplicityLimit

/-! The sharp inverse-square correction for every test of the original number of stable matchings. -/

set_option pp.fullNames true
open Finset Filter MeasureTheory StableMarriage.Unbalanced
open scoped Topology Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem centered_coefficient {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    coefficient n (n^2-2) (fun j => f j-f 1) =
      coefficient n (n^2-2) multipleTest * (f 2-f 1) := by
  classical
  unfold coefficient
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  unfold weight avg
  simp_rw [centered_value hn r.val r.property _ f]
  rw [←sum_mul]
  ring

theorem original_test_limit {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 *
      ((∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-f 1))
      atTop (𝓝 ((n.choose 2:ℝ)/4*(f 2-f 1))) := by
  have h := second_order hn f
  rw [centered_coefficient hn,multiplicity_coefficient hn] at h
  convert h using 2
  have hf : (((n^2-2).factorial:ℕ):ℝ)≠0 := by positivity
  field_simp

theorem original_first_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(expectedNumStableMatchings n m-1)) atTop (𝓝 ((n.choose 2:ℝ)/4)) := by
  have H := original_test_limit hn (fun j => (j:ℝ))
  norm_num only [Nat.cast_one,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,mul_one] at H
  exact H

theorem original_second_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(secondMomentNumStableMatchings n m-1)) atTop
      (𝓝 ((n.choose 2:ℝ)/4*3)) := by
  have H := original_test_limit hn (fun j => (j:ℝ)^2)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_pow,show (2:ℝ)^2-1=3 by norm_num] at H
  exact H

theorem original_ratio_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*
      (secondMomentNumStableMatchings n m/(expectedNumStableMatchings n m)^2-1))
      atTop (𝓝 ((n.choose 2:ℝ)/4)) := by
  let a := expectedNumStableMatchings n
  let b := secondMomentNumStableMatchings n
  let C := (n.choose 2:ℝ)/4
  have A : Tendsto (fun m : ℕ => (m:ℝ)^2*(a m-1)) atTop (𝓝 C) := original_first_limit hn
  have B : Tendsto (fun m : ℕ => (m:ℝ)^2*(b m-1)) atTop (𝓝 (C*3)) := original_second_limit hn
  have nz : ∀ᶠ m : ℕ in atTop, (m:ℝ)≠0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact_mod_cast (show m≠0 by omega)
  have A₀ : Tendsto a atTop (𝓝 1) := by
    have L := (A.mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2)).add_const 1
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at L
    apply L.congr'
    filter_upwards [nz] with m hm
    field_simp
    ring
  have pos := A₀.eventually_ne (by norm_num : (1:ℝ)≠0)
  have H := (B.sub (A.mul (A₀.add_const 1))).div (A₀.pow 2) (by norm_num)
  have hC : (C*3-C*(1+1))/1^2=C := by ring
  rw [hC] at H
  apply H.congr'
  filter_upwards [pos] with m hm
  change ((m:ℝ)^2*(b m-1)-(m:ℝ)^2*(a m-1)*(a m+1))/(a m)^2=(m:ℝ)^2*(b m/(a m)^2-1)
  field_simp
  ring

#print axioms Arxiv.«1701.08900».RankPatterns.original_test_limit
#print axioms Arxiv.«1701.08900».RankPatterns.original_ratio_limit

end Arxiv.«1701.08900».RankPatterns
