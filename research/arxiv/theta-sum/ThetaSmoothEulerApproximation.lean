import ThetaSmoothHarmonicBoxes
import ThetaFiniteGeometricError

/-! A finite product of Euler factors for L(1,χ) approximates its square in the prime-conductor mean. -/
namespace Arxiv.«2501.03234».ThetaSmoothEulerApproximation
open Finset Filter Real DirichletCharacter ThetaSmoothHarmonicBoxes ThetaSparseSquareApproximation
open ThetaFiniteGeometricError ThetaPrimitiveMomentLower
noncomputable section

variable {p : ℕ} [Fact p.Prime]
def partialEuler (s : Finset ℕ) (χ : DirichletCharacter ℂ p) := ∏ j∈s,(1-χ (j:ZMod p)/(j:ℂ))⁻¹

theorem uniform (s : Finset ℕ) (hs : ∀ j∈s,j.Prime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ p : ℕ,∀ [Fact p.Prime],∀ χ : DirichletCharacter ℂ p,
      ‖poly (box s B) χ^2-partialEuler s χ^2‖ ≤ ε := by
  let C : ℝ := s.card*4^s.card*2*(2*4^s.card)
  have h : Tendsto (fun B : ℕ => C*(1/2:ℝ)^B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).const_mul C
  filter_upwards [h.eventually_le_const he] with B hB
  intro p inst χ
  let x (j : ℕ) := χ (j:ZMod p)/(j:ℂ)
  have hx (j) (hj : j∈s) : ‖x j‖≤1/2 := by
    have hj₂ : (2:ℝ)≤j := by exact_mod_cast (hs j hj).two_le
    dsimp only [x]
    rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ (by linarith : 0<(j:ℝ)) (by norm_num)]
    linarith [χ.norm_le_one (j:ZMod p)]
  let f (j : ℕ) := geom (x j) B
  let g (j : ℕ) := (1-x j)⁻¹
  have hf (j) (hj : j∈s) : ‖f j‖≤4 := (bounds (x j) (hx j hj) B).2.1
  have hg (j) (hj : j∈s) : ‖g j‖≤4 := ((bounds (x j) (hx j hj) B).1).trans (by norm_num)
  have e := products s f g (by norm_num : (1:ℝ)≤4) (by positivity : (0:ℝ)≤2*(1/2:ℝ)^B) hf hg
    (fun j hj => (bounds (x j) (hx j hj) B).2.2)
  have normBound (u : ℕ → ℂ) (hu : ∀ j∈s,‖u j‖≤4) : ‖s.prod u‖≤4^s.card := by
    rw [norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) hu).trans_eq (prod_const _)
  have add : ‖s.prod f+s.prod g‖≤2*4^s.card :=
    (norm_add_le ..).trans (by linarith [normBound f hf,normBound g hg])
  have fe : poly (box s B) χ=s.prod f := by
    rw [geometric χ hs B,Finset.prod_subtype s (fun _ => Iff.rfl) f]
    rfl
  rw [fe,show partialEuler s χ=s.prod g from rfl,sq_sub_sq,norm_mul,mul_comm]
  calc
    _ ≤ s.card*4^s.card*(2*(1/2:ℝ)^B)*(2*4^s.card) :=
      mul_le_mul e add (norm_nonneg _) (by positivity)
    _ = C*(1/2:ℝ)^B := by dsimp [C];ring
    _ ≤ ε := hB

theorem approximates {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ s : Finset ℕ, (∀ j∈s,j.Prime) → (∀ n∈Ico 1 M,n.primeFactors ⊆ s) →
    ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
      2*(∑ χ∈good p,‖LFunction χ 1^2-partialEuler s χ^2‖^2) ≤ ε*p.totient := by
  have δ : 0<ε/4 := by positivity
  filter_upwards [ThetaSparseSquareApproximation.approximates δ] with M hM
  intro s hs hsub
  obtain ⟨B,hc,hg⟩ := ((covers M hsub).and (uniform s hs (Real.sqrt_pos.mpr δ))).exists
  filter_upwards [hM (box s B) hc (positive hs),eventually_gt_atTop (2:ℕ)] with p hL hp
  intro inst
  let L := fun χ : DirichletCharacter ℂ p => LFunction χ 1^2
  let A := fun χ : DirichletCharacter ℂ p => poly (box s B) χ^2
  let E := fun χ : DirichletCharacter ℂ p => partialEuler s χ^2
  have H (χ : DirichletCharacter ℂ p) (_ : χ∈good p) :
      ‖L χ-E χ‖^2 ≤ 2*‖L χ-A χ‖^2+2*(ε/4) := by
    have d := pow_le_pow_left₀ (norm_nonneg _) (@hg p inst χ) 2
    rw [Real.sq_sqrt δ.le] at d
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (L χ) (A χ) (E χ)) 2
    change ‖A χ-E χ‖^2≤_ at d
    nlinarith only [a,d,sq_nonneg (‖L χ-A χ‖-‖A χ-E χ‖)]
  have F := sum_le_sum H
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at F
  have J := @hL inst
  change 2*(∑ χ∈good p,‖L χ-A χ‖^2) ≤ _ at J
  change 2*(∑ χ∈good p,‖L χ-E χ‖^2) ≤ _
  have K := ThetaShortPrimeOrthogonality.count hp
  nlinarith only [F,J,congrArg (fun t : ℝ => t*(ε/4)) K]

#print axioms uniform
#print axioms approximates
end
end Arxiv.«2501.03234».ThetaSmoothEulerApproximation
