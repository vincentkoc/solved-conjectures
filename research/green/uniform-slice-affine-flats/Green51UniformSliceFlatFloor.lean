import Green51UniformSliceFlatTail
import Green51CriticalSliceExamples
import Green51SparseFlatAsymptotic

/-! # The typical lower flat dimension on the actual fixed-cardinality slice -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise

noncomputable def low_inputs (n s : ℕ) : Finset (Finset (Cube n)) :=
  ((univ : Finset (Cube n)).powersetCard s).filter fun B => flat_dim B < Nat.log 2 n-3

theorem floor_subset {n s : ℕ} (two : 2 ≤ s) {lam : ℝ} (mass : 1/2 ≤ lam) :
    low_inputs n s ⊆ atypical n s lam (1/24) := by
  classical
  intro A ha
  obtain ⟨inS,low⟩ := mem_filter.mp ha
  have cardA := (mem_powersetCard.mp inS).2
  have small : 4*(A+A).card < 2^n := by
    by_contra! h
    have k := Green51SparseFlatMatchings.all_dense_lower (b:=2) (A+A) (by simpa using h)
    change Nat.log 2 n-3 ≤ flat_dim A at k
    exact (not_lt_of_ge k) low
  have tiny : ((A+A).card:ℝ)/(2:ℝ)^n < 1/4 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have sr : 4*((A+A).card:ℝ) < (2:ℝ)^n := by exact_mod_cast small
    linarith
  have pos : 0 < exp lam := exp_pos _
  have ex := add_one_le_exp lam
  have inv : exp (-lam) ≤ 2/3 := by
    rw [exp_neg,inv_le_comm₀ pos (by norm_num)]
    norm_num
    linarith
  refine mem_filter.mpr ⟨inS,({0}:Finset ℕ),?_⟩
  rw [sumset_atom A (two.trans_eq cardA.symm),sum_singleton]
  simp only [poisson_mass,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,one_mul,div_one]
  exact (show 1/24 ≤ 1-((A+A).card:ℝ)/2^n-exp (-lam) by linarith).trans (le_abs_self _)

theorem floor_rate (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k ≤ 2^(d k)) {lam : ℝ} (hl : 1/2 ≤ lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((low_inputs (d k) (s k)).card:ℝ)/((2^(d k)).choose (s k):ℝ) ≤ C*exp (-a*((2:ℝ)^(d k)/(s k:ℝ))) := by
  obtain ⟨a,C,ap,cp,tail⟩ := Green51SlicePoissonHistogram.exponential_rate d s gd gs room (by linarith : 0≤lam) mass
    (by norm_num : (0:ℝ)<1/24)
  refine ⟨a,C,ap,cp,?_⟩
  filter_upwards [tail,(tendsto_atTop.mp gs) 2] with k bound sz
  exact (div_le_div_of_nonneg_right (show ((low_inputs (d k) (s k)).card:ℝ) ≤
    (atypical (d k) (s k) lam (1/24)).card by exact_mod_cast card_le_card (floor_subset sz hl)) (by positivity)).trans bound

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.low_inputs
#print axioms Green51UniformSliceFlatLaw.floor_subset
#print axioms Green51UniformSliceFlatLaw.floor_rate
