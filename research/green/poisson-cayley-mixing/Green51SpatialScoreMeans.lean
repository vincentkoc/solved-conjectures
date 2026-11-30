import Green51SpatialSliceScores

/-! # A single-direction centering formula for spatial tests -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51UniformSliceSpectrum
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def score_mean {n : ℕ} (s : ℕ) (w : Cube n→ℝ) (v : ℕ→ℝ) : ℝ :=
  (∑ A∈Ω n s,score w v A)/(Ω n s).card

noncomputable def direction_average {n : ℕ} (s : ℕ) (v : ℕ→ℝ) (a : Cube n) : ℝ :=
  (∑ A∈Ω n s,v ((representatives A a).card/2))/(Ω n s).card

theorem score_expectation {n : ℕ} (s : ℕ) (w : Cube n→ℝ) (v : ℕ→ℝ)
    (large : 3≤Fintype.card (Cube n)) {a : Cube n} (nz : a≠0) :
    score_mean s w v=(∑ z∈univ.erase 0,w z)*direction_average s v a := by
  have common (z : Cube n) (h : z≠0) :
      (∑ A∈Ω n s,v ((representatives A z).card/2))=
        pair_tests (Fintype.card (Cube n)) s (fun x _ => v (x/2)) := by
    obtain ⟨b,hb,ne⟩ := other_direction large h
    exact test_sum h hb ne s (fun x _ => v (x/2))
  unfold score_mean direction_average score
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [←mul_div_assoc,sum_mul]
  apply congrArg (fun x : ℝ => x/(Ω n s).card)
  apply sum_congr rfl
  intro z hz;rw [common z (mem_erase.mp hz).1,common a nz]

theorem probability_bounds {n : ℕ} (s : ℕ) (v : ℕ→ℝ) (vv : ∀ j, 0≤v j ∧ v j≤1)
    (a : Cube n) : 0≤direction_average s v a ∧ direction_average s v a≤1 := by
  unfold direction_average
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (vv _).1) (by positivity)
  by_cases empty : (Ω n s).card=0
  · simp [empty]
  have pos : (0:ℝ)<(Ω n s).card := by exact_mod_cast Nat.pos_of_ne_zero empty
  rw [div_le_one pos]
  calc _ ≤ ∑ _A∈Ω n s,(1:ℝ) := sum_le_sum fun A _ => (vv _).2
       _ = _ := by simp

theorem zero_sum_center {n : ℕ} (s : ℕ) (w : Cube n→ℝ) (v : ℕ→ℝ)
    (ww : ∑ z,w z=0) (wb : |w 0|≤1) (vv : ∀ j,0≤v j ∧ v j≤1)
    (large : 3≤Fintype.card (Cube n)) {a : Cube n} (nz : a≠0) : |score_mean s w v|≤1 := by
  have erase := sum_erase_add (univ : Finset (Cube n)) w (mem_univ (0:Cube n))
  rw [ww] at erase
  have eq : (∑ z∈univ.erase 0,w z)= -w 0 := by linarith
  rw [score_expectation s w v large nz,eq,abs_mul,abs_neg,abs_of_nonneg (probability_bounds s v vv a).1]
  simpa using mul_le_mul wb (probability_bounds s v vv a).2 (probability_bounds s v vv a).1 (by norm_num : (0:ℝ)≤1)

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.score_mean
#print axioms Green51PoissonCayleyMixing.direction_average
#print axioms Green51PoissonCayleyMixing.score_expectation
#print axioms Green51PoissonCayleyMixing.probability_bounds
#print axioms Green51PoissonCayleyMixing.zero_sum_center
