import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

/-! Extension of an asymptotically factorial-periodic statistic on odd integers. -/
namespace Arxiv.«2501.03234».ThetaOddTargetProfiles
open Filter Nat
open scoped Topology
noncomputable section

/-- The odd part of the profinite integers, described by finite-coordinate
agreement with arbitrarily large odd natural representatives. -/
def Target := {x : ℕ → ℕ // ∀ k Y : ℕ, ∃ n : ℕ, Odd n ∧ Y≤n ∧
    ∀ j≤k,n%j.factorial=x j}
instance : TopologicalSpace Target := inferInstanceAs (TopologicalSpace (Subtype _))

def embed (n : ℕ) (hn : Odd n) : Target := by
  refine ⟨fun j => n%j.factorial,fun k Y => ⟨n+2*(Y*k.factorial),?_,?_,?_⟩⟩
  · obtain ⟨a,ha⟩ := hn
    exact ⟨a+Y*k.factorial,by omega⟩
  · have h := Nat.le_mul_of_pos_right Y (factorial_pos k)
    omega
  · intro j hj
    have hd : j.factorial∣2*(Y*k.factorial) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (factorial_dvd_factorial hj) Y) 2
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]

def Approx (f : ℕ → ℝ) := ∀ ε : ℝ,0<ε → ∃ k : ℕ, ∃ g : ℕ → ℝ,
  ∀ᶠ n : ℕ in atTop, Odd n → |f n-g (n%k.factorial)|≤ε

/-- A single continuous function of the profinite odd target predicts f with
vanishing error. This also implies convergence along every profinitely convergent
sequence of odd targets tending to infinity. -/
theorem extension {f : ℕ → ℝ} (hf : Approx f) :
    ∃ F : Target → ℝ, Continuous F ∧ ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ hn : Odd n, |f n-F (embed n hn)|≤ε := by
  let e (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have he (i : ℕ) : 0<e i := by dsimp [e];positivity
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k g h using (fun i => hf (e i) (he i))
  let G (i : ℕ) (x : Target) := g i (x.1 (k i))
  have hnear (i j : ℕ) (x : Target) : dist (G i x) (G j x) ≤ e i+e j := by
    obtain ⟨Y,hY⟩ := eventually_atTop.mp ((h i).and (h j))
    obtain ⟨n,hn,hny,hx⟩ := x.2 (max (k i) (k j)) Y
    have a := (hY n hny).1 hn
    have b := (hY n hny).2 hn
    dsimp [G]
    rw [←hx _ (le_max_left ..),←hx _ (le_max_right ..)]
    exact (dist_triangle _ (f n) _).trans (add_le_add (by rwa [Real.dist_eq,abs_sub_comm]) b)
  have hc (x : Target) : CauchySeq (fun i => G i x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 0<ε/2 by linarith))
    exact ⟨N,fun i hi j hj => lt_of_le_of_lt (hnear i j x) (by linarith only [hN i hi,hN j hj])⟩
  choose F hF using (fun x => cauchySeq_tendsto_of_complete (hc x))
  have hdist (i : ℕ) (x : Target) : dist (F x) (G i x)≤e i := by
    have hl : Tendsto (fun j => e j+e i) atTop (𝓝 (e i)) := by simpa using hlim.add_const (e i)
    exact le_of_tendsto_of_tendsto' ((hF x).dist tendsto_const_nhds) hl (fun j => hnear j i x)
  have huni : TendstoUniformly G F atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with i hi x
    exact (hdist i x).trans_lt hi
  have hcont (i : ℕ) : Continuous (G i) :=
    (continuous_of_discreteTopology (f:=g i)).comp ((continuous_apply (k i)).comp continuous_subtype_val)
  refine ⟨F,huni.continuous (Frequently.of_forall hcont),?_⟩
  intro ε hε
  obtain ⟨i,hi⟩ := (hlim.eventually_lt_const (show 0<ε/2 by linarith)).exists
  filter_upwards [h i] with n hn ho
  have hh := hdist i (embed n ho)
  rw [dist_comm,Real.dist_eq] at hh
  have ha := hn ho
  change |g i (n%(k i).factorial)-F (embed n ho)|≤e i at hh
  have ht := dist_triangle (f n) (g i (n%(k i).factorial)) (F (embed n ho))
  simp only [Real.dist_eq] at ht
  linarith only [ht,hh,ha,hi]

#print axioms extension
end
end Arxiv.«2501.03234».ThetaOddTargetProfiles
