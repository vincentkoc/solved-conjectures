import FurstenbergModeEnergy

/-! Equality of circle measures from all Fourier coefficients using density of trigonometric polynomials. -/
noncomputable section
open MeasureTheory AddCircle Complex Filter Set
open scoped Topology
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem continuous_test_integral (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Continuous (fun f : C(UnitAddCircle,ℂ) => ∫ x,f x ∂μ) := by
  let T := ContinuousMap.toLp (E:=ℂ) 1 μ ℂ
  have cont := (continuous_integral (μ:=μ) (G:=ℂ)).comp T.continuous
  apply cont.congr
  intro f
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ f)

theorem measure_eq {μ ν : Measure UnitAddCircle} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (coeffs : ∀ k,coefficient μ k=coefficient ν k) : μ=ν := by
  let I := fun (ρ : Measure UnitAddCircle) (f : C(UnitAddCircle,ℂ)) => ∫ x,f x ∂ρ
  have eq (f : C(UnitAddCircle,ℂ)) : I μ f=I ν f := by
    let D := Submodule.span ℂ (Set.range (@fourier 1))
    have sub : (D : Set C(UnitAddCircle,ℂ)) ⊆ {f | I μ f=I ν f} := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx => obtain ⟨k,rfl⟩ := hx;exact coeffs k
      | zero => simp [I]
      | add x y _ _ hx hy =>
        have it (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] (g : C(UnitAddCircle,ℂ)) : Integrable g ρ :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change (∫ t,x t+y t ∂μ)=(∫ t,x t+y t ∂ν)
        rw [integral_add (it μ _) (it μ _),integral_add (it ν _) (it ν _)]
        exact congrArg₂ (·+·) hx hy
      | smul c x _ hx =>
        change (∫ t,c*x t ∂μ)=(∫ t,c*x t ∂ν)
        rw [integral_const_mul,integral_const_mul]
        exact congrArg (c*·) hx
    have cl := closure_minimal sub (isClosed_eq (continuous_test_integral μ) (continuous_test_integral ν))
    apply cl
    change f∈D.topologicalClosure
    rw [show D.topologicalClosure=⊤ from span_fourier_closure_eq_top]
    trivial
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(UnitAddCircle,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have e := eq g
  change (∫ x,(f x:ℂ) ∂μ)=(∫ x,(f x:ℂ) ∂ν) at e
  simpa only [integral_complex_ofReal,Complex.ofReal_inj] using e

theorem haar_nonzero {k : ℤ} (hk : k≠0) : coefficient volume k=0 := by
  unfold coefficient
  apply integral_eq_zero_of_add_right_eq_neg
  exact fourier_add_half_inv_index hk (by norm_num)

theorem detects_nonhaar {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] (non : μ≠volume) :
    ∃ k : ℤ,k≠0 ∧ coefficient μ k≠0 := by
  by_contra! no
  apply non
  apply measure_eq
  intro k
  by_cases h : k=0
  · subst k
    simp [coefficient, measureReal_def]
  · rw [no k h,haar_nonzero h]

end Arxiv.id2303_01089.LacunaryEnergy
end

/- The physical Fourier energy of normalized Haar is one at every cutoff. -/
noncomputable section
open MeasureTheory Finset Filter Real
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem haar_energy (N : ℕ) : energy volume N=1 := by
  unfold energy
  rw [sum_eq_single (0:ℤ)]
  · simp [coefficient,measureReal_def]
  · intro k _ hk
    simp [haar_nonzero hk]
  · simp

theorem absorb_scale {K : ℝ} (hK : 0<K) {β : ℝ} (hβ : 0≤β)
    {N : ℝ} (hN : 0≤N) (h : K^2≤N) : N^(β/2) ≤ (N/K)^β := by
  have root := Real.sq_sqrt hN
  have le : K≤Real.sqrt N := (sq_le_sq₀ hK.le (Real.sqrt_nonneg _)).mp (by linarith)
  have div : Real.sqrt N ≤ N/K := (le_div_iff₀ hK).mpr (by nlinarith [mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg N)])
  rw [show β/2=(1/2:ℝ)*β by ring,Real.rpow_mul hN,←Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) div hβ

end Arxiv.id2303_01089.LacunaryEnergy
end

/- Quantitative growth in the physical spectrum and a Haar criterion for the canonical measure. -/
noncomputable section
open Real MeasureTheory Filter
namespace Arxiv.id2303_01089.LacunaryEnergy

/-- No fixed positive power is an eventual lower bound for the centered interval energy. -/
def ThinSpectrum (μ : Measure UnitAddCircle) : Prop :=
  ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ in atTop,energy μ N<(N:ℝ)^ε

theorem mode_lower_bound {p s : ℕ} (hb : 3≤p^s) {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (inv : MeasurePreserving (Tn p) μ μ) {m : ℤ} (hm : m≠0) (hu : coefficient μ m≠0)
    {N : ℕ} (hN : m.natAbs≤N) :
    ((N:ℝ)/((m.natAbs:ℝ)*(p^s:ℕ)))^((2*‖coefficient μ m‖^2/9)/Real.log (p^s:ℕ)) ≤ energy μ N := by
  exact all_cutoffs (energy_mono μ) (Int.natAbs_pos.mpr hm) (by omega : 1<p^s)
    (by positivity) (geometric_energy hb inv hm hu) hN

theorem nonhaar_growth {p : ℕ} (hp : 2≤p) {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (inv : MeasurePreserving (Tn p) μ μ) (non : μ≠volume) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ N : ℕ in atTop,(N:ℝ)^ε≤energy μ N := by
  obtain ⟨m,hm,hu⟩ := detects_nonhaar non
  have hb : 3≤p^2 := by nlinarith
  have hM := Int.natAbs_pos.mpr hm
  let K := m.natAbs*(p^2)
  let β := (2*‖coefficient μ m‖^2/9)/Real.log (p^2:ℕ)
  have b1 : (1:ℝ)<(p^2:ℕ) := by exact_mod_cast (by omega : 1<p^2)
  have hβ : 0<β := div_pos (by have := norm_pos_iff.mpr hu; positivity) (Real.log_pos b1)
  refine ⟨β/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop m.natAbs, eventually_ge_atTop (K^2)] with N nM nK
  have hK : 0<K := Nat.mul_pos hM (by omega)
  have bound : (N:ℝ)^(β/2)≤((N:ℝ)/(K:ℝ))^β :=
    absorb_scale (by exact_mod_cast hK) hβ.le (by positivity) (by exact_mod_cast nK)
  exact bound.trans (by simpa only [K,Nat.cast_mul,β] using mode_lower_bound hb inv hm hu nM)

theorem haar_iff_thin {p : ℕ} (hp : 2≤p) {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (inv : MeasurePreserving (Tn p) μ μ) : μ=volume ↔ ThinSpectrum μ := by
  constructor
  · rintro rfl ε hε
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    rw [haar_energy]
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1<N)) hε
  · intro thin
    by_contra non
    obtain ⟨ε,hε,lower⟩ := nonhaar_growth hp inv non
    obtain ⟨N,lt,le⟩ := ((thin ε hε).and_eventually lower).exists
    exact (not_lt_of_ge le) lt

/-- Conjecture 1.3 under the additional Fourier-energy hypothesis. -/
theorem source_conditional {p q : ℕ} (hp : 2≤p) (_hq : 2≤q) (_hpq : Nat.MultiplicativelyIndependent p q)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] [Arxiv.id2303_01089.MeasureTheory.IsAtomLess μ]
    (hmup : MeasurePreserving (Tn p) μ μ) (_hmuq : MeasurePreserving (Tn q) μ μ)
    (thin : ThinSpectrum μ) : μ=volume := (haar_iff_thin hp hmup).mpr thin

end Arxiv.id2303_01089.LacunaryEnergy
end

/- Compare the energy criterion with every hypothesis of the pinned conjecture. -/
noncomputable section
open MeasureTheory
namespace Arxiv.id2303_01089.LacunaryEnergy

def SourceClaim (P : Measure UnitAddCircle → Prop) : Prop :=
  ∀ {p q : ℕ}, 2≤p → 2≤q → Nat.MultiplicativelyIndependent p q →
    ∀ {μ : Measure UnitAddCircle}, [IsProbabilityMeasure μ] → [Arxiv.id2303_01089.MeasureTheory.IsAtomLess μ] →
      MeasurePreserving (Tn p) μ μ → MeasurePreserving (Tn q) μ μ → P μ

#check (@Arxiv.id2303_01089.conjecture_1_3 : SourceClaim (·=volume))

theorem source_iff_thin : SourceClaim (·=volume) ↔ SourceClaim ThinSpectrum := by
  constructor
  · intro h p q hp hq hi μ hprob hatom kp kq
    exact (haar_iff_thin hp kp).mp (h hp hq hi kp kq)
  · intro h p q hp hq hi μ hprob hatom kp kq
    exact source_conditional hp hq hi kp kq (h hp hq hi kp kq)

end Arxiv.id2303_01089.LacunaryEnergy
end

#print axioms Arxiv.id2303_01089.LacunaryEnergy.continuous_test_integral
#print axioms Arxiv.id2303_01089.LacunaryEnergy.measure_eq
#print axioms Arxiv.id2303_01089.LacunaryEnergy.haar_nonzero
#print axioms Arxiv.id2303_01089.LacunaryEnergy.detects_nonhaar
#print axioms Arxiv.id2303_01089.LacunaryEnergy.haar_energy
#print axioms Arxiv.id2303_01089.LacunaryEnergy.absorb_scale
#print axioms Arxiv.id2303_01089.LacunaryEnergy.mode_lower_bound
#print axioms Arxiv.id2303_01089.LacunaryEnergy.nonhaar_growth
#print axioms Arxiv.id2303_01089.LacunaryEnergy.haar_iff_thin
#print axioms Arxiv.id2303_01089.LacunaryEnergy.source_conditional
#print axioms Arxiv.id2303_01089.LacunaryEnergy.source_iff_thin
