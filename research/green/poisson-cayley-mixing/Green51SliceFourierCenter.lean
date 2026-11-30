import Green51RealWalshOrthogonality
import Green51SpatialScoreMeans

/-! # Centering every binary Fourier row at the common direction law -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

noncomputable def response {n : ℕ} (v : ℕ→ℝ) (A : Finset (Cube n)) (a : Cube n) : ℝ :=
  v ((representatives A a).card/2)

noncomputable def centered_response {n : ℕ} (v : ℕ→ℝ) (A : Finset (Cube n)) (p : ℝ) : Cube n→ℝ :=
  fun z => response v A z-p

theorem centered_fourier {n : ℕ} (s : ℕ) (large : 3≤Fintype.card (Cube n))
    (v : ℕ→ℝ) (A : Finset (Cube n)) (r a : Cube n) (nz : a≠0) :
    fourier (centered_response v A (direction_average s v a)) r=
      score (phase r) v A-score_mean s (phase r) v+(response v A 0-direction_average s v a) := by
  classical
  let p := direction_average s v a
  rw [score_expectation s (phase r) v large nz]
  unfold fourier
  rw [←sum_erase_add _ _ (mem_univ (0:Cube n))]
  simp only [centered_response,phase_zero,mul_one]
  apply congrArg (· +(response v A 0-p))
  unfold score response
  rw [sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro z _;ring

noncomputable def atom_test (j k : ℕ) : ℝ := if k=j then 1 else 0

theorem average_atom {n : ℕ} (s : ℕ) (a : Cube n) (j : ℕ) :
    direction_average s (atom_test j) a=point_probability n s a j := by
  classical
  unfold direction_average atom_test point_probability
  rw [Green51UniformSliceSpectrum.slice_card]
  simp [Cube,←sum_filter]

theorem fourier_comparison {n : ℕ} (s : ℕ) (large : 3≤Fintype.card (Cube n))
    (v : ℕ→ℝ) (vv : ∀ j,0≤v j ∧ v j≤1) (A : Finset (Cube n)) (r a : Cube n) (nz : a≠0)
    (q : ℝ) {T : ℝ} (dev : |score (phase r) v A-score_mean s (phase r) v|≤T) :
    |fourier (centered_response v A q) r|≤T+1+(2:ℝ)^n*|direction_average s v a-q| := by
  let p := direction_average s v a
  have pos := probability_bounds s v vv a
  have unit : |response v A 0-p|≤1 := abs_le.mpr ⟨by
    dsimp [response,p];linarith only [(vv ((representatives A 0).card/2)).1,pos.2],by
    dsimp [response,p];linarith only [(vv ((representatives A 0).card/2)).2,pos.1]⟩
  have first : |fourier (centered_response v A p) r|≤T+1 := by
    rw [centered_fourier s large v A r a nz]
    exact (abs_add_le ..).trans (add_le_add dev unit)
  have split : fourier (centered_response v A q) r=fourier (centered_response v A p) r+(p-q)*∑ z,phase r z := by
    unfold fourier centered_response
    rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intros;ring
  have count : |∑ z,phase r z|≤(2:ℝ)^n := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp [phase_abs,Cube]
  rw [split]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add first (by simpa [mul_comm] using mul_le_mul_of_nonneg_left count (abs_nonneg (p-q)))

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.response
#print axioms Green51PoissonCayleyMixing.centered_response
#print axioms Green51PoissonCayleyMixing.centered_fourier
#print axioms Green51PoissonCayleyMixing.atom_test
#print axioms Green51PoissonCayleyMixing.average_atom
#print axioms Green51PoissonCayleyMixing.fourier_comparison
