import Green51ThinningDensityMesh
import Green51CriticalEditParameters

/-! # An interval of limiting densities attainable at one exact subsample size -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51RootedSumsetInfluence
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem endpoint_rate (r : ℕ) (d s t : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gt : Tendsto t atTop atTop)
    {nu : ℝ} (pos : 0<nu) (mass : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(d i+r))) atTop (𝓝 nu))
    (cap : ∀ᶠ i in atTop,2^r*t i≤ s i ∧ s i≤2^(d i+r)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => (((absent_cell (d i) r (s i) (t i) ((2:ℝ)^r*nu) ε ∪ absent_sample (d i+r) (s i) (t i) nu ε).card:ℝ)/
      ((2^(d i+r)).choose (s i):ℝ))) atTop (𝓝 0) := by
  have gn : Tendsto (fun i => d i+r) atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right (d i) r) gd
  let mu := (2:ℝ)^r*nu
  have mp : 0< mu := by dsimp [mu];positivity
  have scaled : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 mu) := by
    apply (mass.const_mul ((2:ℝ)^r)).congr
    intro i
    rw [pow_add]
    field_simp
  obtain ⟨K,params⟩ := critical_room d t gd mp scaled
  have localroom := params.mono (fun i h => h.2.2.1)
  have ts (i : ℕ) : t i≤2^r*t i := Nat.le_mul_of_pos_left _ (by positivity)
  have fullroom := cap.mono fun i p => (ts i).trans (p.1.trans p.2)
  have cells := (sumset_density d t gd gt localroom mp.le scaled ep).const_mul ((2:ℝ)^r)
  have whole := sumset_density (fun i => d i+r) t gn gt fullroom pos.le mass ep
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using cells.add whole)
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [cap,localroom] with i p rn
    have sub := card_union_le (absent_cell (d i) r (s i) (t i) mu ε) (absent_sample (d i+r) (s i) (t i) nu ε)
    have cell := absent_cell_bound p.2 rn p.1 mu ε
    have bulk := absent_sample_bound ((ts i).trans p.1) p.2 nu ε
    calc _ ≤ (((absent_cell (d i) r (s i) (t i) mu ε).card:ℝ)+(absent_sample (d i+r) (s i) (t i) nu ε).card)/
           ((2^(d i+r)).choose (s i):ℝ) := by
             apply div_le_div_of_nonneg_right _ (by positivity)
             rw [←Nat.cast_add];exact Nat.cast_le.mpr sub
         _ ≤ _ := by rw [add_div];exact add_le_add cell bulk

theorem exact_interval (r : ℕ) (d s t : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gt : Tendsto t atTop atTop)
    {nu : ℝ} (pos : 0<nu) (mass : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(d i+r))) atTop (𝓝 nu))
    (cap : ∀ᶠ i in atTop,2^r*t i≤ s i ∧ s i≤2^(d i+r)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((spectrum_failures (d i+r) (s i) (t i)
      ((1-exp (-((2:ℝ)^r*nu)))/(2:ℝ)^r) (1-exp (-nu)) ε).card:ℝ)/((2^(d i+r)).choose (s i):ℝ)) atTop (𝓝 0) := by
  have tcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp gt
  have tiny : Tendsto (fun i => (t i:ℝ)/(2:ℝ)^(d i+r)) atTop (𝓝 0) := by
    apply ((mass.const_mul 2).div_atTop tcast).congr'
    filter_upwards [(tendsto_atTop.mp gt) 1] with i sp
    have nz : (t i:ℝ)≠0 := by exact_mod_cast (show t i≠0 by omega)
    change 2*((t i:ℝ)^2/(2*(2:ℝ)^(d i+r)))/(t i:ℝ)=_
    field_simp
  have total := endpoint_rate r d s t gd gt pos mass cap ep
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [tiny.eventually_lt_const ep] with i fine
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (spectrum_subset (d i) r (s i) (t i) ((2:ℝ)^r*nu) nu ε ep fine)

theorem half_interval_width (nu : ℝ) :
    (1-exp (-nu))-(1-exp (-(2*nu)))/2=(1-exp (-nu))^2/2 := by
  rw [show -(2*nu)=(-nu)+(-nu) by ring,exp_add]
  ring

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.endpoint_rate
#print axioms Green51ThinnedSumsetInterval.exact_interval
#print axioms Green51ThinnedSumsetInterval.half_interval_width
