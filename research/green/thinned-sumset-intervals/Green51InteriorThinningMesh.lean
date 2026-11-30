import Green51SubsampleSpectrumLimit

/-! # One sample attains all interior density levels to one exchange step -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def mesh_failures (n s t : ℕ) (l u δ : ℝ) :=
  (slice n s).filter fun P => ∃ z : ℝ,l+δ≤z ∧ z≤u-δ ∧
    ∀ C⊆P,C.card=t → ¬(z*(2:ℝ)^n≤((C+C).card:ℝ) ∧ ((C+C).card:ℝ)≤z*(2:ℝ)^n+t)

theorem fine_mesh_subset (d r s t : ℕ) (mu nu δ : ℝ) (dp : 0<δ) :
    mesh_failures (d+r) s t ((1-exp (-mu))/(2:ℝ)^r) (1-exp (-nu)) δ ⊆
      absent_cell d r s t mu δ ∪ absent_sample (d+r) s t nu δ := by
  classical
  intro P bad
  obtain ⟨mem,z,l,u,all⟩ := mem_filter.mp bad
  by_contra no
  obtain ⟨A,ap,at',lo,B,bp,bt,hi⟩ := good_endpoints dp mem no
  have first : ((A+A).card:ℝ)/(2:ℝ)^(d+r)≤z := by linarith
  have last : z≤((B+B).card:ℝ)/(2:ℝ)^(d+r) := by linarith
  have np : 0<(2:ℝ)^(d+r) := by positivity
  obtain ⟨C,cp,ct,v,w⟩ := spectrum_mesh ap bp at' bt ((div_le_iff₀ np).mp first) ((le_div_iff₀ np).mp last)
  exact all C cp ct ⟨v,w⟩

theorem interior_interval (r : ℕ) (d s t : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gt : Tendsto t atTop atTop)
    {nu : ℝ} (pos : 0<nu) (mass : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(d i+r))) atTop (𝓝 nu))
    (cap : ∀ᶠ i in atTop,2^r*t i≤ s i ∧ s i≤2^(d i+r)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((mesh_failures (d i+r) (s i) (t i)
      ((1-exp (-((2:ℝ)^r*nu)))/(2:ℝ)^r) (1-exp (-nu)) ε).card:ℝ)/((2^(d i+r)).choose (s i):ℝ)) atTop (𝓝 0) := by
  have total := endpoint_rate r d s t gd gt pos mass cap ep
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
  · exact Eventually.of_forall fun i => by positivity
  · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (fine_mesh_subset (d i) r (s i) (t i) ((2:ℝ)^r*nu) nu ε ep)) (by positivity)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.mesh_failures
#print axioms Green51ThinnedSumsetInterval.fine_mesh_subset
#print axioms Green51ThinnedSumsetInterval.interior_interval
