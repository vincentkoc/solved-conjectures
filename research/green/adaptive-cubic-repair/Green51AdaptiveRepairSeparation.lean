import Green51LogarithmicRepairLoad
import Green51PhysicalOneRowRepair

/-! # An observed correction succeeds while every fixed number of fresh random rows fails -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51PowerOrbitOptima Green51RandomCubicWindow Green51SparseCoverTime
open Green51CubicStoppingTimes
open scoped Classical Topology

namespace Green51AdaptiveShearRepair

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sampling_cost (m n : ℕ → ℕ) (go : Tendsto m atTop atTop) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (le : ∀ i,n i≤2*m i) : Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)) atTop (𝓝 0) := by
  have small : Tendsto (fun i => (m i:ℝ)*(1/(2:ℝ)^(m i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,div_pow,one_pow] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp go
  refine squeeze_zero (fun _ => by positivity) ?_ (show Tendsto (fun i => 2*((m i:ℝ)*(1/(2:ℝ)^(m i)))) atTop (𝓝 0) by simpa using small.const_mul 2)
  intro i
  rw [dim,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast le i

theorem calibrated_failure (m e n : ℕ → ℕ) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (cost : Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)) atTop (𝓝 0))
    (vanish : Tendsto (fun i => orbitError (K i) (2^(e i+m i)-3)) atTop (𝓝 0))
    (cap : ∀ i,loadAt (K i) (m i) (e i) (n i)≤targetMass (orbitError (K i) (2^(e i+m i)-3)))
    (z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i) :
    Tendsto (fun i => event_mean (fun v => ¬shatters (m i) (e i) (z i v) v)) atTop (𝓝 0) := by
  let d := fun i => 2^(e i+m i)-3
  let ε := fun i => orbitError (K i) (d i)
  have pos := fun i => (orbit_error_size (K:=K i) (d i)).1
  have log := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨vanish,Eventually.of_forall pos⟩)
  have grow : Tendsto (fun i => -(Real.log (ε i))) atTop atTop := tendsto_neg_atBot_atTop.comp log
  have sqrtlim := Real.continuous_sqrt.continuousAt.tendsto.comp vanish
  have high : Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)+2*Real.sqrt (ε i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero,add_zero] using cost.add (sqrtlim.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall (fun i => (event_unit _).1)) _ high
  filter_upwards [grow.eventually_ge_atTop 2] with i hi
  let h : ℝ := (orbit (K i) (d i)).card
  let q : ℝ := Fintype.card (K i)
  let t := q*rate (n i)
  let μ := h*t
  have mu : loadAt (K i) (m i) (e i) (n i)=μ := by unfold loadAt μ h t q d;ring
  have upper : μ≤-(Real.log (ε i))/2 := by
    have bd := cap i
    rw [mu,targetMass,max_eq_right (by linarith : 1≤-(Real.log (ε i))/2)] at bd
    exact bd
  have root := small_exponential (pos i) upper
  have st : t≤ε i*μ := by
    have t0 : 0≤t := by unfold t q rate;positivity
    have bd := mul_le_mul_of_nonneg_right (orbit_error_size (K:=K i) (d i)).2 t0
    change 1*t≤h*ε i*t at bd
    calc
      t ≤ h*ε i*t := by simpa only [one_mul] using bd
      _ = ε i*μ := by dsimp only [μ]; ring
  have exp := mul_le_mul_of_nonneg_left (show μ≤Real.exp μ by linarith [Real.add_one_le_exp μ]) (pos i).le
  have orig := shattering_failure (hm i) (dim i) (e i) (z i)
  change _≤(n i:ℝ)/q+t+ε i*Real.exp μ at orig
  exact orig.trans (by linarith [st.trans (exp.trans root)])

theorem blind_failure (m e n : ℕ → ℕ) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (grow : Tendsto (fun i => loadAt (K i) (m i) (e i) (n i)) atTop atTop)
    (z : (i : ℕ) → ℕ → K i) (extra : ℕ) :
    Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0) := by
  have factor : ∀ i,loadAt (K i) (m i) (e i) (n i+extra)=loadAt (K i) (m i) (e i) (n i)*rate extra := by
    intro i
    simp [loadAt,rate,pow_add]
    ring
  have enlarged := grow.atTop_mul_const (show 0<rate extra by unfold rate;positivity)
  have denom : Tendsto (fun i => 1+loadAt (K i) (m i) (e i) (n i)*rate extra) atTop atTop :=
    tendsto_atTop_mono (fun i => by change loadAt (K i) (m i) (e i) (n i)*rate extra ≤ 1+loadAt (K i) (m i) (e i) (n i)*rate extra; linarith) enlarged
  have zero : Tendsto (fun i => 1/(1+loadAt (K i) (m i) (e i) (n i)*rate extra)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop denom
  refine squeeze_zero (fun i => (chance_unit _ _ _).1) ?_ zero
  intro i
  have h := (prefix_bounds (hm i) (dim i) (z i) (e i) (n i+extra)).2
  rw [factor] at h
  have nn := load_nonneg (K:=K i) (m i) (e i) (n i)
  have rr : 0≤rate extra := by unfold rate; positivity
  exact (le_div_iff₀ (by positivity)).mpr h

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.sampling_cost
#print axioms Green51AdaptiveShearRepair.calibrated_failure
#print axioms Green51AdaptiveShearRepair.blind_failure
