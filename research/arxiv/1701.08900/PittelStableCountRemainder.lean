import PittelOriginalMomentAsymptotics
import PittelBinomialCorrection

/-! A third-order remainder on the original stable-matching test expectations. -/

set_option pp.fullNames true
open Filter Finset MeasureTheory StableMarriage.Unbalanced Asymptotics
open scoped Topology

namespace Arxiv.«1701.08900».RankPatterns

theorem quotient_correction {u v : ℕ → ℝ} {A B D : ℝ}
    (hu : Tendsto (fun m : ℕ => (m:ℝ)*(u m-A)) atTop (𝓝 B))
    (hv : Tendsto v atTop (𝓝 1))
    (hd : Tendsto (fun m : ℕ => (m:ℝ)*(v m-1)) atTop (𝓝 D)) :
    Tendsto (fun m : ℕ => (m:ℝ)*(u m/v m-A)) atTop (𝓝 (B-A*D)) := by
  have H := (hu.sub (hd.const_mul A)).div hv (by norm_num)
  rw [div_one] at H
  apply H.congr'
  filter_upwards [hv.eventually_ne (by norm_num : (1:ℝ)≠0)] with m hm
  simp only [Pi.div_apply]
  field_simp
  ring

theorem third_order {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => (m:ℝ)*((m:ℝ)^2*
      ((∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-f 1)-
      (n.choose 2:ℝ)/4*(f 2-f 1))) atTop (𝓝 L) := by
  let j := n^2-3
  let c := fun k => coefficient n k (fun v => f v-f 1)
  have e : n^2-2=j+1 := by dsimp [j];have := Nat.mul_le_mul hn hn;rw [pow_two];omega
  have U := scaled_poly_correction j c
  have V := (scaled_desc n).pow n
  simp only [one_pow] at V
  have D := scaled_power_correction (scaled_desc n) (scaled_desc_correction n) n
  have H := quotient_correction U V D
  refine ⟨_,H.congr' ?_⟩
  have A : c (j+1)/(j+1).factorial=(n.choose 2:ℝ)/4*(f 2-f 1) := by
    rw [←e,show c (n^2-2)=_ from centered_coefficient hn f,multiplicity_coefficient hn]
    have hf : (((n^2-2).factorial:ℕ):ℝ)≠0 := by positivity
    field_simp
  filter_upwards [normalized_identity hn f] with m hm
  rw [e] at hm
  rw [A]
  have he : j+1+1=j+2 := by omega
  exact congrArg (fun x : ℝ => (m:ℝ)*(x-(n.choose 2:ℝ)/4*(f 2-f 1))) (by simpa only [he] using hm)

theorem original_remainder {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℝ) :
    (fun m : ℕ => (∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-
      f 1-((n.choose 2:ℝ)/4*(f 2-f 1))/(m:ℝ)^2) =O[atTop] (fun m : ℕ => 1/(m:ℝ)^3) := by
  obtain ⟨L,h⟩ := third_order hn f
  have H := h.isBigO_one ℝ
  rw [Asymptotics.isBigO_iff] at H ⊢
  obtain ⟨c,hc⟩ := H
  use c
  filter_upwards [hc,eventually_ge_atTop 1] with m hm hn'
  simp only [Real.norm_eq_abs,abs_one,mul_one] at hm
  have pos : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let x := (∫ p : Profile n m, f (numStableMatchings p) ∂(uniformProfile n m).toMeasure)-f 1
  let b := (n.choose 2:ℝ)/4*(f 2-f 1)
  change |x-b/(m:ℝ)^2| ≤ c*|1/(m:ℝ)^3|
  have e : x-b/(m:ℝ)^2=((m:ℝ)*((m:ℝ)^2*x-b))/(m:ℝ)^3 := by field_simp
  rw [e,abs_div,abs_of_pos (pow_pos pos _),abs_of_pos (show 0<1/(m:ℝ)^3 by positivity),mul_one_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

#print axioms Arxiv.«1701.08900».RankPatterns.third_order
#print axioms Arxiv.«1701.08900».RankPatterns.original_remainder

end Arxiv.«1701.08900».RankPatterns
