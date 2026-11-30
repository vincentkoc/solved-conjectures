import Green51InducedTriangleCounts
import Green51CriticalSliceExamples

/-! # Limiting frequencies of triangles on distinct vertices in the ordinary sumset graph -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def triangle_failures (n s : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ε≤|triangle_density A-(1-exp (-lam))^3|

theorem triangle_subset {n s : ℕ} (sz : 2≤ s) (lam : ℝ) {ε : ℝ} (ep : 0<ε)
    (small : 3/(2:ℝ)^n<ε/2) : triangle_failures n s lam ε⊆pattern_failures n s 3 lam (ε/2) := by
  intro A hA
  obtain ⟨mem,bad⟩ := mem_filter.mp hA
  by_contra good
  have estimate := triangle_comparison A mem sz good
  linarith only [ep,small,bad,estimate]

theorem triangle_limit (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((triangle_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ))
      atTop (𝓝 0) := by
  have small : Tendsto (fun k => 3/(2:ℝ)^(d k)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (binary_growth d gd)
  have ev := small.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Green51PoissonPatternCounts.original d s gd gs room hl mass 3 (show 0<ε/2 by positivity))
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [ev,(tendsto_atTop.mp gs) 2] with k hk sz
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (triangle_subset sz lam ep hk)) (by positivity)

theorem triangle_dyadic (c j : ℕ) (hc : 0<c) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k : ℕ => ((triangle_failures (2*k+j) (c*2^k) ((c:ℝ)^2/(2*2^j)) ε).card:ℝ)/
      ((2^(2*k+j)).choose (c*2^k):ℝ)) atTop (𝓝 0) := by
  have grow : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  apply triangle_limit _ _ (tendsto_atTop_mono (fun k => show k≤2*k+j by omega) tendsto_id)
    (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ hc) grow) ?_ (by positivity) ?_ ep
  · filter_upwards [(tendsto_atTop.mp grow) c] with k hk
    have eq : 2^(2*k+j)=2^k*(2^k*2^j) := by rw [show 2*k=k+k by omega,pow_add,pow_add];ring
    rw [eq,mul_comm c]
    exact Nat.mul_le_mul_left _ (hk.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · exact tendsto_const_nhds.congr fun k => (dyadic_parameter c j k).symm

theorem triangle_even {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k : ℕ => ((triangle_failures (2*k) (2^k) (1/2) ε).card:ℝ)/
      ((2^(2*k)).choose (2^k):ℝ)) atTop (𝓝 0) := by
  simpa using triangle_dyadic 1 0 (by decide) ep

theorem triangle_odd {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k : ℕ => ((triangle_failures (2*k+1) (2*2^k) 1 ε).card:ℝ)/
      ((2^(2*k+1)).choose (2*2^k):ℝ)) atTop (𝓝 0) := by
  convert triangle_dyadic 2 1 (by decide) ep using 1 <;> norm_num

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.triangle_failures
#print axioms Green51PoissonPatternCounts.triangle_subset
#print axioms Green51PoissonPatternCounts.triangle_limit
#print axioms Green51PoissonPatternCounts.triangle_dyadic
#print axioms Green51PoissonPatternCounts.triangle_even
#print axioms Green51PoissonPatternCounts.triangle_odd
