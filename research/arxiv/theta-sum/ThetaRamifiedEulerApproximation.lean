import ThetaRamifiedSquareApproximation
import ThetaSmoothHarmonicBoxes
import ThetaFiniteGeometricError

/-! Finite Euler products approximate squared L-values in the primitive odd character mean at composite conductors. -/
namespace Arxiv.«2501.03234».ThetaRamifiedEulerApproximation
open Finset Filter Real DirichletCharacter ThetaRamifiedHarmonicGrid ThetaSmoothHarmonicBoxes
open ThetaFiniteGeometricError ThetaPrimitiveMomentLower ThetaPrimeTensorEnergy
noncomputable section

def localProduct {q : ℕ} (s : Finset ℕ) (χ : DirichletCharacter ℂ q) := ∏ j∈s,(1-χ (j:ZMod q)/(j:ℂ))⁻¹

theorem geometric {q : ℕ} (χ : DirichletCharacter ℂ q) {s : Finset ℕ}
    (hs : ∀ j∈s,j.Prime) (B : ℕ) :
    poly (box s B) χ=∏ j∈s,geom (χ (j:ZMod q)/(j:ℂ)) B := by
  classical
  unfold ThetaRamifiedHarmonicGrid.poly ThetaSmoothHarmonicBoxes.box
  rw [sum_image (fun _ _ _ _ h => unique_labels _ (fun j : s => hs j j.property) Subtype.val_injective h),
    Finset.prod_subtype s (fun _ => Iff.rfl)]
  simp only [geom,Fintype.prod_sum]
  apply sum_congr rfl;intro a _
  simp [label,Nat.cast_prod,Finset.prod_div_distrib,div_pow]

theorem uniform (s : Finset ℕ) (hs : ∀ j∈s,j.Prime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ‖poly (box s B) χ^2-localProduct s χ^2‖ ≤ ε := by
  let C : ℝ := s.card*4^s.card*2*(2*4^s.card)
  have h : Tendsto (fun B : ℕ => C*(1/2:ℝ)^B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).const_mul C
  filter_upwards [h.eventually_le_const he] with B hB
  intro q χ
  let x (j : ℕ) := χ (j:ZMod q)/(j:ℂ)
  have hx (j) (hj : j∈s) : ‖x j‖≤1/2 := by
    have hj₂ : (2:ℝ)≤j := by exact_mod_cast (hs j hj).two_le
    dsimp only [x]
    rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ (by linarith : 0<(j:ℝ)) (by norm_num)]
    linarith [χ.norm_le_one (j:ZMod q)]
  let f (j : ℕ) := geom (x j) B
  let g (j : ℕ) := (1-x j)⁻¹
  have hf (j) (hj : j∈s) : ‖f j‖≤4 := (bounds (x j) (hx j hj) B).2.1
  have hg (j) (hj : j∈s) : ‖g j‖≤4 := ((bounds (x j) (hx j hj) B).1).trans (by norm_num)
  have e := products s f g (by norm_num : (1:ℝ)≤4) (by positivity : (0:ℝ)≤2*(1/2:ℝ)^B) hf hg
    (fun j hj => (bounds (x j) (hx j hj) B).2.2)
  have normBound (u : ℕ → ℂ) (hu : ∀ j∈s,‖u j‖≤4) : ‖s.prod u‖≤4^s.card := by
    rw [norm_prod];exact (prod_le_prod (fun _ _ => norm_nonneg _) hu).trans_eq (prod_const _)
  have add : ‖s.prod f+s.prod g‖≤2*4^s.card := (norm_add_le ..).trans (by linarith [normBound f hf,normBound g hg])
  rw [geometric χ hs B,show localProduct s χ=s.prod g from rfl,sq_sub_sq,norm_mul,mul_comm]
  calc _ ≤ s.card*4^s.card*(2*(1/2:ℝ)^B)*(2*4^s.card) := mul_le_mul e add (norm_nonneg _) (by positivity)
       _ = C*(1/2:ℝ)^B := by dsimp [C];ring
       _ ≤ ε := hB

theorem original {ε : ℝ} (he : 0<ε) :
    ∀ᶠ M : ℕ in atTop,∀ s : Finset ℕ,(∀ j∈s,j.Prime) → (∀ n∈Ico 1 M,n.primeFactors⊆s) →
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
      ∑ χ∈good q,‖LFunction χ 1^2-localProduct s χ^2‖^2 ≤ ε*(good q).card := by
  have δ : 0<ε/4 := by positivity
  filter_upwards [ThetaRamifiedSquareApproximation.arbitrary δ] with M hM
  intro s hs hsub
  obtain ⟨B,hc,hg⟩ := ((covers M hsub).and (uniform s hs (sqrt_pos.mpr δ))).exists
  filter_upwards [hM (box s B) hc (positive hs)] with q hL
  intro inst ho
  let L := fun χ : DirichletCharacter ℂ q => LFunction χ 1^2
  let A := fun χ : DirichletCharacter ℂ q => poly (box s B) χ^2
  let E := fun χ : DirichletCharacter ℂ q => localProduct s χ^2
  have H (χ : DirichletCharacter ℂ q) (_ : χ∈good q) :
      ‖L χ-E χ‖^2 ≤ 2*‖L χ-A χ‖^2+2*(ε/4) := by
    have d := pow_le_pow_left₀ (norm_nonneg _) (hg χ) 2
    rw [sq_sqrt δ.le] at d
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (L χ) (A χ) (E χ)) 2
    change ‖A χ-E χ‖^2≤_ at d
    nlinarith only [a,d,sq_nonneg (‖L χ-A χ‖-‖A χ-E χ‖)]
  have F := sum_le_sum H
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at F
  have J := @hL inst ho
  change (∑ χ∈good q,‖L χ-A χ‖^2)≤_ at J
  change (∑ χ∈good q,‖L χ-E χ‖^2)≤_
  linarith only [F,J]

#print axioms geometric
#print axioms original
end
end Arxiv.«2501.03234».ThetaRamifiedEulerApproximation
