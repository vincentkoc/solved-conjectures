import Mathlib

/-! A finite Taylor test for a one-sided limit of a quotient of real analytic functions. -/

open Filter Finset
open scoped Topology

namespace Arxiv.«2607.05349».MomentTest

private theorem leading {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ)
    (hz : ∀ i < k, iteratedDeriv i f 0 = 0) :
    ∃ F : ℝ → ℝ, ContinuousAt F 0 ∧ F 0 = iteratedDeriv k f 0 / k.factorial ∧
      ∀ᶠ t in 𝓝 0, f t = t^k * F t := by
  obtain ⟨R, hR, expansion⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (k+1)
  refine ⟨fun t => iteratedDeriv k f 0 / k.factorial + t * R t,
    continuousAt_const.add (continuousAt_id.mul hR.continuousAt), by simp, ?_⟩
  filter_upwards [expansion] with t ht
  have vanish : (∑ i ∈ range k, (t^i / i.factorial) • iteratedDeriv i f 0) = 0 :=
    sum_eq_zero (fun i hi => by rw [hz i (mem_range.mp hi), smul_zero])
  rw [sum_range_succ, vanish, zero_add, smul_eq_mul, smul_eq_mul, pow_succ] at ht
  rw [ht]
  ring

theorem quotient_limit {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    {k : ℕ} (gz : ∀ i < k, iteratedDeriv i g 0 = 0) (gn : iteratedDeriv k g 0 ≠ 0)
    (fz : ∀ i < k, iteratedDeriv i f 0 = 0) :
    Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 (iteratedDeriv k f 0 / iteratedDeriv k g 0)) := by
  obtain ⟨F, cf, f0, ef⟩ := leading hf k fz
  obtain ⟨G, cg, g0, eg⟩ := leading hg k gz
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have nG : G 0 ≠ 0 := g0 ▸ div_ne_zero gn hfac
  have t := (cf.tendsto.div cg.tendsto nG).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have lim : F 0 / G 0 = iteratedDeriv k f 0 / iteratedDeriv k g 0 := by
    rw [f0,g0]; field_simp
  rw [← lim]
  apply t.congr'
  filter_upwards [ef.filter_mono nhdsWithin_le_nhds, eg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h1 h2 ht
  have n : t ≠ (0 : ℝ) := (Set.mem_Ioi.mp ht).ne'
  rw [h1,h2, mul_div_mul_left _ _ (pow_ne_zero k n)]
  rfl

theorem quotient_necessity {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    {k : ℕ} (gz : ∀ i < k, iteratedDeriv i g 0 = 0) (gn : iteratedDeriv k g 0 ≠ 0)
    {v : ℝ} (h : Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 v)) :
    ∀ i < k, iteratedDeriv i f 0 = 0 := by
  classical
  by_contra! bad
  obtain ⟨i, hi, nz⟩ := bad
  let ex : ∃ j : ℕ, iteratedDeriv j f 0 ≠ 0 := ⟨i, nz⟩
  let j := Nat.find ex
  have hj : j < k := (Nat.find_min' ex nz).trans_lt hi
  obtain ⟨F, cf, f0, ef⟩ := leading hf j (fun m hm => by
    simpa using Nat.find_min ex hm)
  obtain ⟨G, cg, g0, eg⟩ := leading hg k gz
  have nG : G 0 ≠ 0 := g0 ▸ div_ne_zero gn (by positivity)
  have nF : F 0 ≠ 0 := f0 ▸ div_ne_zero (Nat.find_spec ex) (by positivity)
  have tp : Tendsto (fun t : ℝ => t^(k-j)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : k-j ≠ 0)] using
      ((continuousAt_id (x := (0:ℝ))).tendsto.pow (k-j)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have lim := (h.mul tp).mul (cg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have Fzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simp only [mul_zero, zero_mul] at lim
    apply lim.congr'
    filter_upwards [ef.filter_mono nhdsWithin_le_nhds, eg.filter_mono nhdsWithin_le_nhds,
      (cg.eventually_ne nG).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 ng ht
    have nt : t ≠ (0:ℝ) := (Set.mem_Ioi.mp ht).ne'
    rw [h1, h2, show t^k = t^j * t^(k-j) by rw [← pow_add]; congr 1; omega]
    field_simp
  exact nF (tendsto_nhds_unique (cf.tendsto.mono_left nhdsWithin_le_nhds) Fzero)

/-- A numerator of smaller order gives a pole with an explicit nonzero leading coefficient. -/
theorem quotient_pole {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    {j k : ℕ} (hj : j ≤ k) (fz : ∀ i < j, iteratedDeriv i f 0 = 0)
    (gz : ∀ i < k, iteratedDeriv i g 0 = 0) (gn : iteratedDeriv k g 0 ≠ 0) :
    Tendsto (fun t => t^(k-j) * (f t / g t)) (𝓝[>] 0)
      (𝓝 ((iteratedDeriv j f 0 / j.factorial) / (iteratedDeriv k g 0 / k.factorial))) := by
  obtain ⟨F, cf, f0, ef⟩ := leading hf j fz
  obtain ⟨G, cg, g0, eg⟩ := leading hg k gz
  rw [← f0, ← g0]
  have nG : G 0 ≠ 0 := g0 ▸ div_ne_zero gn (by positivity)
  apply ((cf.tendsto.div cg.tendsto nG).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [ef.filter_mono nhdsWithin_le_nhds, eg.filter_mono nhdsWithin_le_nhds,
    (cg.eventually_ne nG).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 h2 ng ht
  have nt : t ≠ (0:ℝ) := (Set.mem_Ioi.mp ht).ne'
  change F t / G t = _
  rw [h1, h2, show t^k = t^j * t^(k-j) by rw [← pow_add, Nat.add_sub_of_le hj]]
  field_simp

#print axioms Arxiv.«2607.05349».MomentTest.quotient_pole
#print axioms Arxiv.«2607.05349».MomentTest.quotient_limit
#print axioms Arxiv.«2607.05349».MomentTest.quotient_necessity

end Arxiv.«2607.05349».MomentTest
