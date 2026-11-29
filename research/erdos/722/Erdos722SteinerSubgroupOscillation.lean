import Erdos722LabelledSubgroupLimits
import Erdos722SteinerParityConstants

/-! # Oscillation of the count of labelled Steiner point groups -/

namespace Erdos722.SlopeLimit
open Filter Topology SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- A single asymptotic constant cannot describe the counts in both parities,
even when the maximal filling is chosen anew at each dimension. -/
theorem labelled_count_oscillation (T : ℕ → ℕ)
    (rep : ∀ d (hd : 3≤d), ∃ g : Gauge d, ∃ off : BlockOffsets (cubeRule d),
      T d=Nat.card (Attainable hd g off)) (c : ℝ) :
    ¬Tendsto (fun d : ℕ => (T d:ℝ)/scale d) atTop (𝓝 c) := by
  intro convergence
  have h : Tendsto totalWeight atTop (𝓝 c) := by
    apply convergence.congr'
    filter_upwards [eventually_ge_atTop 3] with d hd
    obtain ⟨g,off,eq⟩ := rep d hd
    rw [eq]
    exact (group_weight_sum hd g off).tsum_eq.symm
  have parity (e : ℕ) : parityConstant e=c := by
    have grow : Tendsto (fun n : ℕ => 2*n+e) atTop atTop := tendsto_atTop.2
      (fun m => (eventually_ge_atTop m).mono (fun n hn => by omega))
    exact tendsto_nhds_unique (totalWeight_limit e) (h.comp grow)
  exact ((constants_separated.1.trans constants_separated.2).ne) ((parity 1).trans (parity 0).symm)

/-- For every finite dimension the specified profile occurs as a full
point subgroup of any maximal filling in that dimension. -/
theorem profile_realized (k t u v w h d : ℕ) (hd : 3≤d) (dim : ambient k t u v w h=d)
    (g : Gauge d) (off : BlockOffsets (cubeRule d)) :
    ∃ H : Attainable hd g off, groupKey hd g off H=(k,u+h,v+h,w+h,h) := by
  have pos : 0<(count k t u v w h:ℝ) := by
    rw [count_formula]
    exact div_pos (mul_pos (powTwo_pos _) (phi_bounds _).1)
      (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (phi_bounds k).1 (phi_bounds t).1)
        (phi_bounds u).1) (phi_bounds v).1) (phi_bounds w).1) (phi_bounds h).1)
  have nz : 0<count k t u v w h := by exact_mod_cast pos
  unfold count at nz
  rw [dim,←group_stratum hd g off] at nz
  obtain ⟨H,eq⟩ := (Nat.card_pos_iff.mp nz).1
  exact ⟨H,eq⟩

#print axioms labelled_count_oscillation
#print axioms profile_realized
end
end Erdos722.SlopeLimit