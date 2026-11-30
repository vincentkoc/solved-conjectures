import Green51CenteredScoreEstimates
import Green51SliceFourierCenter

/-! # Exceptional fraction for the complete set of binary Fourier rows -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def menu_failures (n s m : ℕ) (τ : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ r : Cube n, ∃ j∈range m, τ≤|score (phase r) (atom_test j) A-score_mean s (phase r) (atom_test j)|

theorem menu_bound {n s m : ℕ} (room : s≤2^n) (sp : 0< s) {δ η K : ℝ} (dp : 0<δ) (hp : 0<η)
    (cap : η≤1) (small : 4*η*K≤δ) (budget : (s:ℝ)^2≤K*(2:ℝ)^n) :
    ((menu_failures n s m (δ*(2:ℝ)^n)).card:ℝ)/((2^n).choose s:ℝ)≤
      ((2:ℝ)^n*m)*(2*exp (-(η*δ/4)*((2:ℝ)^n/s))) := by
  classical
  let N := (2:ℝ)^n
  let I := (univ : Finset (Cube n)) ×ˢ range m
  let B (i : Cube n×ℕ) := score_bad s (phase i.1) (atom_test i.2) (δ*N)
  have sub : menu_failures n s m (δ*N)⊆I.biUnion B := by
    intro A ha
    obtain ⟨mem,r,j,hj,h⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨(r,j),mem_product.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨mem,h⟩⟩
  have num : ((menu_failures n s m (δ*N)).card:ℝ)≤∑ i∈I,((B i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  have all (i : Cube n×ℕ) : ((B i).card:ℝ)/((2^n).choose s:ℝ)≤2*exp (-(η*δ/4)*(N/s)) :=
    critical_score room sp _ _ (fun a => (phase_abs ..).le)
      (fun j => by unfold atom_test;split_ifs <;> norm_num) dp hp cap small budget
  calc _ ≤ _ := div_le_div_of_nonneg_right num (show (0:ℝ)≤((2^n).choose s:ℝ) by positivity)
       _ = _ := sum_div ..
       _ ≤ ∑ _i∈I,2*exp (-(η*δ/4)*(N/s)) := sum_le_sum fun i _ => all i
       _ = _ := by simp [I,Cube,N,mul_assoc]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.menu_failures
#print axioms Green51PoissonCayleyMixing.menu_bound
