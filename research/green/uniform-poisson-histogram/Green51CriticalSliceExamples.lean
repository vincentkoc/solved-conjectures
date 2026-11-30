import Green51SliceSumsetDensity
import Green51EmpiricalTotalVariation

/-! # Square-root slice sizes with an explicit Poisson parameter in both parities -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise

theorem dyadic_parameter (c j : ℕ) (k : ℕ) :
    ((c*2^k:ℕ):ℝ)^2/(2*(2:ℝ)^(2*k+j))=(c:ℝ)^2/(2*2^j) := by
  push_cast
  rw [pow_add,show 2*k=k*2 by omega,pow_mul]
  field_simp
  <;> ring

private theorem dyadic_inputs (c j : ℕ) (pos : 0<c) :
    Tendsto (fun k : ℕ => 2*k+j) atTop atTop ∧
    Tendsto (fun k : ℕ => c*2^k) atTop atTop ∧ ∀ᶠ k in atTop,c*2^k≤2^(2*k+j) := by
  have g : Tendsto (fun k : ℕ => 2^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  constructor
  · apply tendsto_atTop_mono (fun k => show k≤2*k+j by omega) tendsto_id
  constructor
  · exact tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ pos) g
  filter_upwards [(tendsto_atTop.mp g) c] with k h
  have eq : 2^(2*k+j)=2^k*(2^k*2^j) := by rw [show 2*k=k+k by omega,pow_add,pow_add];ring
  rw [eq,mul_comm c]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem dyadic_histogram (c j : ℕ) (pc : 0<c) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k : ℕ => ((atypical (2*k+j) (c*2^k) ((c:ℝ)^2/(2*2^j)) ε).card:ℝ)/
      ((2^(2*k+j)).choose (c*2^k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨gd,gs,room⟩ := dyadic_inputs c j pc
  exact original _ _ gd gs room (by positivity)
    (by simpa only [dyadic_parameter] using (tendsto_const_nhds (f:=atTop) (x:=(c:ℝ)^2/(2*2^j)) :
      Tendsto (fun _ : ℕ => (c:ℝ)^2/(2*2^j)) atTop _)) ep

theorem dyadic_sumset (c j : ℕ) (pc : 0<c) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k : ℕ => ((sumset_failures (2*k+j) (c*2^k) ((c:ℝ)^2/(2*2^j)) ε).card:ℝ)/
      ((2^(2*k+j)).choose (c*2^k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨gd,gs,room⟩ := dyadic_inputs c j pc
  exact sumset_density _ _ gd gs room (by positivity)
    (by simpa only [dyadic_parameter] using (tendsto_const_nhds (f:=atTop) (x:=(c:ℝ)^2/(2*2^j)) :
      Tendsto (fun _ : ℕ => (c:ℝ)^2/(2*2^j)) atTop _)) ep

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.dyadic_parameter
#print axioms Green51SlicePoissonHistogram.dyadic_histogram
#print axioms Green51SlicePoissonHistogram.dyadic_sumset
