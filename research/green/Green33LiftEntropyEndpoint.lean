import Green33LayerLiftEntropy
import Green33FixedKernelWitnesses

/-! The exact rarity exponent on witnesses of the pinned ordinary Green problem. -/
open Finset Filter Green33StrictReduction Green33RobustLifts
open scoped Topology Pointwise
namespace Green33LiftRecovery

/-- Green 33 holds exactly when strict witnesses at each fixed kernel
order have the optimal log-probability exponent for every sublinear
hole allowance, under both independent point and independent layer shifts. -/
theorem green_iff_lift_entropy : OrdinaryLimit ↔
    ∀ K : ℕ+, ∃ m : ℕ → ℕ+, ∃ T : ∀ i,Finset (ZMod (m i*K)),
      Tendsto (fun i => (m i*K).val) atTop atTop ∧ (∀ i,StrictCover (T i)) ∧
      Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (m i*K).val) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ h : ℕ → ℕ, Tendsto (fun i => (h i : ℝ)/((m i*K).val : ℝ)) atTop (𝓝 0) →
        Tendsto (fun i => Real.log (pointProbability (n:=m i*K) (m:=m i) (projection (m i) K) (T i) (h i))/(T i).card) atTop (𝓝 (-Real.log K)) ∧
        Tendsto (fun i => Real.log (layerProbability (n:=m i*K) (m:=m i) (projection (m i) K) (T i) (h i))/(T i).card) atTop (𝓝 (-Real.log K)) := by
  classical
  have cover {N : ℕ+} (A : Finset (ZMod N)) (strict : StrictCover A) : A+A=univ := by
    apply eq_univ_of_forall
    intro y; obtain ⟨a,ha,b,hb,_,rfl⟩ := strict y; exact add_mem_add ha hb
  constructor
  · intro green K
    obtain ⟨m,T,grow,strict,crit,_⟩ := Green33KernelLaw.green_iff_fixed_binomial.mp green K
    refine ⟨m,T,grow,strict,crit,?_⟩
    intro h loss
    let n (i : ℕ) := m i*K
    let π (i : ℕ) : ZMod (n i) →+ ZMod (m i) := projection (m i) K
    have full (i : ℕ) : T i + T i = univ := cover (N:=m i*K) (T i) (strict i)
    have dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro i
      rw [full i, card_univ, ZMod.card]
      simp [n]
    have initial (i : ℕ) : (T i+T i)ᶜ.card≤h i := by rw [full i]; simp
    exact ⟨point_probability_rate n m T π (fun i => onto (m i) K) K.val (fun i => kernel_order (m i) K) h grow crit dense loss
      (Eventually.of_forall fun i => ⟨0,zero_phase (n:=n i) (m:=m i) (π i) (T i) (h i) (initial i)⟩),
      layer_probability_rate n m T π (fun i => onto (m i) K) K.val (fun i => kernel_order (m i) K) h grow crit dense loss
      (Eventually.of_forall fun i => ⟨0,zero_occupied (n:=n i) (m:=m i) (π i) (T i) (h i) (initial i)⟩)⟩
  · intro g ε ep
    obtain ⟨m,T,grow,strict,crit,_⟩ := g 1
    apply frequently_atTop.mpr
    intro R
    obtain ⟨i,hi,near⟩ := ((grow.eventually (eventually_ge_atTop R.val)).and (Metric.tendsto_nhds.mp crit ε ep)).exists
    exact ⟨m i*1,hi,T i,cover (N:=m i*1) (T i) (strict i),by rw [Real.dist_eq] at near; convert near using 1; norm_cast⟩
#print axioms green_iff_lift_entropy
end Green33LiftRecovery
