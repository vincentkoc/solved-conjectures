import Green42GridIntegralLimit
import Green42SampledKernelStability

/-! From all finite positive sampling matrices to a uniform bound throughout the support interval. -/

open Filter Set MeasureTheory Green42GridIntegralLimit Green42DiagonalAverages
open Green42FiniteToeplitzCertificate Green42SampledKernelStability
open scoped Topology Interval

namespace Green42ContinuousTentEstimate

noncomputable def tent (x : ℝ) : ℝ := max 0 (1-|x|/2)

def positiveSamples (f : ℝ → ℝ) : Prop :=
  ∀ N, 0<N → ∀ L, (matrix (fun j => f (point N j)) L).PosSemidef

theorem on_interval (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0=1)
    (support : ∀ x, 2 ≤ x → f x=0) (pos : positiveSamples f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) :
    let q := ∫ t in (0:ℝ)..2,f t
    0 ≤ q ∧ q ≤ 1 ∧ |f x-(1-x/2)| ≤ Real.sqrt (q*(1-q))/2+2*(1-q) := by
  let j (N : ℕ) := ⌊(x/2)*(N:ℝ)⌋₊
  have nonneg : 0 ≤ x/2 := by linarith [hx.1]
  have hj (N : ℕ) : j N ≤ N := by
    have fl := Nat.floor_le (mul_nonneg nonneg (Nat.cast_nonneg N))
    have l : x/2 ≤ 1 := by linarith [hx.2]
    have h : ((j N:ℕ):ℝ) ≤ N := fl.trans (by simpa using mul_le_mul_of_nonneg_right l (Nat.cast_nonneg N : (0:ℝ) ≤ N))
    exact_mod_cast h
  have frac : Tendsto (fun N : ℕ => (j N:ℝ)/N) atTop (𝓝 (x/2)) :=
    (tendsto_nat_floor_mul_div_atTop nonneg).comp tendsto_natCast_atTop_atTop
  have loc : Tendsto (fun N => point N (j N)) atTop (𝓝 x) := by
    convert frac.const_mul 2 using 1
    · ext N
      simp [point]
      ring
    · ring
  have border : Tendsto (fun N => ((N-j N:ℕ):ℝ)/N) atTop (𝓝 (1-x/2)) := by
    apply (tendsto_const_nhds.sub frac).congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Nat.cast_sub (hj N),sub_div,div_self (by exact_mod_cast hN.ne')]
  let q (N : ℕ) := row (fun i => f (point N i)) N/N
  have ls := row_limit f hf
  have limq : Tendsto q atTop (𝓝 (∫ t in (0:ℝ)..2,f t)) := ls
  have small (N : ℕ) (hN : 0<N) := bound (fun i => f (point N i)) (by simpa [point] using h0)
    N (j N) hN (hj N) (by
      intro i hi
      apply support
      apply (le_div_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).2
      have h : (N:ℝ) ≤ i := by exact_mod_cast hi
      linarith) (pos N hN)
  have eventual := eventually_gt_atTop (0:ℕ)
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds limq (eventual.mono fun N hN => (small N hN).1),
    le_of_tendsto_of_tendsto limq tendsto_const_nhds (eventual.mono fun N hN => (small N hN).2.1),?_⟩
  have other := (tendsto_const_nhds (x:=(1:ℝ))).sub limq
  exact le_of_tendsto_of_tendsto (((hf.continuousAt.tendsto.comp loc).sub border).abs)
    (((limq.mul other).sqrt.div_const 2).add (other.const_mul 2))
    (eventual.mono fun N hN => (small N hN).2.2)

theorem uniform (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0=1) (even : f.Even)
    (support : ∀ x, 2 ≤ |x| → f x=0) (pos : positiveSamples f) :
    let q := ∫ t in (0:ℝ)..2,f t
    0 ≤ q ∧ q ≤ 1 ∧ ∀ x, |f x-tent x| ≤ Real.sqrt (q*(1-q))/2+2*(1-q) := by
  have sup (x : ℝ) (hx : 2 ≤ x) : f x=0 := support x (hx.trans (le_abs_self _))
  obtain ⟨q0,q1,_⟩ := on_interval f hf h0 sup pos (x:=0) (by norm_num)
  refine ⟨q0,q1,?_⟩
  intro x
  by_cases h : 2 ≤ |x|
  · rw [support x h,tent,max_eq_left (by linarith),sub_self,abs_zero]
    have hn := Real.sqrt_nonneg ((∫ t in (0:ℝ)..2,f t)*(1-(∫ t in (0:ℝ)..2,f t)))
    linarith
  · have eq : f |x|=f x := by
      rcases le_or_gt 0 x with hx|hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx,even]
    have s := (on_interval f hf h0 sup pos (x:=|x|) ⟨abs_nonneg _,by linarith⟩).2.2
    simpa only [eq,tent,max_eq_right (by linarith : 0 ≤ 1-|x|/2)] using s

end Green42ContinuousTentEstimate
