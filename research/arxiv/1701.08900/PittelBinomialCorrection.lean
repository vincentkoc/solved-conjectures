import PittelRankPolynomialScaling

/-! First correction to a normalized falling factorial and to any finite binomial polynomial. -/

set_option pp.fullNames true
open Filter Finset
open scoped Topology

namespace Arxiv.«1701.08900».RankPatterns

theorem scaled_desc_correction (j : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)*((m.descFactorial j:ℝ)/(m:ℝ)^j-1))
      atTop (𝓝 (-(j.choose 2:ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have H := ih.sub ((scaled_desc j).const_mul (j:ℝ))
    have hv : -(j.choose 2:ℝ)-(j:ℝ)*1 = -((j+1).choose 2:ℝ) := by
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_one_right]
      ring
    rw [hv] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with m hm
    have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
    have hle : j ≤ m := by omega
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle,pow_succ]
    field_simp
    ring

theorem scaled_choose_correction (j : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)*((m.choose j:ℝ)/(m:ℝ)^j-1/j.factorial))
      atTop (𝓝 (-(j.choose 2:ℝ)/j.factorial)) := by
  have H := (scaled_desc_correction j).div_const (j.factorial:ℝ)
  apply H.congr
  intro m
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hf : (j.factorial:ℝ)≠0 := by positivity
  ring_nf
  field_simp

theorem scaled_poly_correction (j : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)*
      ((∑ k ∈ range (j+2), (m.choose k:ℝ)*c k)/(m:ℝ)^(j+1)-c (j+1)/(j+1).factorial))
      atTop (𝓝 (c j/j.factorial-((j+1).choose 2:ℝ)*c (j+1)/(j+1).factorial)) := by
  have H := (scaled_polynomial j c).add ((scaled_choose_correction (j+1)).mul_const (c (j+1)))
  convert H.congr' _ using 2
  · ring
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [sum_range_succ (fun k => (m.choose k:ℝ)*c k) (j+1),pow_succ]
  field_simp
  ring

theorem scaled_power_correction {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto u atTop (𝓝 1)) (hc : Tendsto (fun m : ℕ => (m:ℝ)*(u m-1)) atTop (𝓝 L))
    (n : ℕ) : Tendsto (fun m : ℕ => (m:ℝ)*((u m)^n-1)) atTop (𝓝 ((n:ℝ)*L)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := (ih.mul h).add hc
    have he : (n:ℝ)*L*1+L=((n+1:ℕ):ℝ)*L := by push_cast;ring
    rw [he] at H
    apply H.congr
    intro m
    rw [pow_succ]
    ring

#print axioms Arxiv.«1701.08900».RankPatterns.scaled_poly_correction
#print axioms Arxiv.«1701.08900».RankPatterns.scaled_power_correction

end Arxiv.«1701.08900».RankPatterns
