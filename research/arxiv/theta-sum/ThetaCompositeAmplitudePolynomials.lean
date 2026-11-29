import ThetaTensorArithmeticAmplitude
import ThetaRamifiedSquareApproximation
import ThetaUniformEulerCutoff

/-! Finite integer cutoffs for the complex amplitude uniformly in odd composite levels. -/
namespace Arxiv.«2501.03234».ThetaCompositeAmplitudePolynomials
open Finset Filter Real DirichletCharacter ThetaRamifiedHarmonicGrid ThetaPrimitiveMomentLower
open ThetaRamifiedCharacterMean ThetaDirichletEuler
noncomputable section
variable {q : ℕ} [NeZero q]

def truncated (M T : ℕ) (χ : DirichletCharacter ℂ q) :=
  (2-χ 2)^2*(∑ n∈range T,weight χ n)*poly (Ico 1 M) χ^2

omit [NeZero q] in
theorem short_bound (χ : DirichletCharacter ℂ q) (M : ℕ) : ‖poly (Ico 1 M) χ‖ ≤ M := by
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n∈Ico 1 M,(1:ℝ) := by
         apply sum_le_sum;intro n h;rw [norm_div,Complex.norm_natCast]
         have hn := (mem_Ico.mp h).1
         apply (div_le_one (Nat.cast_pos.mpr hn)).mpr
         exact (χ.norm_le_one _).trans (by exact_mod_cast hn)
       _ ≤ _ := by simp

omit [NeZero q] in
theorem two_bound (χ : DirichletCharacter ℂ q) : ‖(2:ℂ)-χ 2‖ ≤ 3 := by
  apply (norm_sub_le ..).trans
  rw [Complex.norm_ofNat]
  linarith only [χ.norm_le_one (2:ZMod q)]

theorem diff (χ : DirichletCharacter ℂ q) (M T : ℕ) :
    ‖target χ-truncated M T χ‖^2 ≤
      2592*‖LFunction χ 1^2-poly (Ico 1 M) χ^2‖^2+
      162*(M:ℝ)^4*‖(∑' n,weight χ n)-∑ n∈range T,weight χ n‖^2 := by
  let A := (2-χ 2)^2
  let V := ∑' n,weight χ n
  let U := ∑ n∈range T,weight χ n
  let L := LFunction χ 1^2
  let B := poly (Ico 1 M) χ^2
  have e : target χ-truncated M T χ=A*V*(L-B)+A*(V-U)*B := by
    unfold truncated target;dsimp only [A,V,U,L,B];ring
  have a : ‖A‖ ≤ 9 := by rw [show A=(2-χ 2)^2 from rfl,norm_pow];simpa only [show (3:ℝ)^2=9 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (two_bound χ) 2
  have b : ‖B‖ ≤ (M:ℝ)^2 := by rw [show B=poly (Ico 1 M) χ^2 from rfl,norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (short_bound χ M) _
  have v := ThetaConductorDecay.product_upper χ
  have hu : ‖target χ-truncated M T χ‖ ≤ 36*‖L-B‖+9*‖V-U‖*(M:ℝ)^2 := by
    rw [e];apply (norm_add_le ..).trans;simp only [norm_mul];apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [show (9:ℝ)*4=36 by norm_num] using mul_le_mul a v (norm_nonneg _) (by norm_num)
    · gcongr
  have H := pow_le_pow_left₀ (norm_nonneg _) hu 2
  change _ ≤ 2592*‖L-B‖^2+162*(M:ℝ)^4*‖V-U‖^2
  nlinarith only [H,sq_nonneg (36*‖L-B‖-9*‖V-U‖*(M:ℝ)^2)]


theorem original {ε : ℝ} (he : 0 < ε) : ∃ M T : ℕ,∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    ∑ χ∈good q,‖target χ-truncated M T χ‖^2 ≤ ε*(good q).card := by
  obtain ⟨M,hM,HH⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ThetaRamifiedSquareApproximation.arbitrary (show 0 < ε/5184 by positivity))).exists
  have hfixed := HH (Ico 1 M) Subset.rfl (by simp)
  have mpos : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  let η := sqrt (ε/(324*(M:ℝ)^4))
  have ηpos : 0 < η := sqrt_pos_of_pos (by positivity)
  have budget : 162*(M:ℝ)^4*η^2=ε/2 := by
    rw [show η^2=ε/(324*(M:ℝ)^4) from sq_sqrt (by positivity)]
    field_simp;ring
  obtain ⟨T,H⟩ := (ThetaUniformEulerCutoff.uniform ηpos).exists
  refine ⟨M,T,?_⟩
  filter_upwards [hfixed] with q hF
  intro inst ho
  have row (χ : DirichletCharacter ℂ q) (_ : χ∈good q) :
      ‖target χ-truncated M T χ‖^2 ≤ 2592*‖LFunction χ 1^2-poly (Ico 1 M) χ^2‖^2+ε/2 := by
    apply (diff χ M T).trans;apply add_le_add (le_refl _)
    rw [←budget];gcongr;exact (H χ).le
  have U := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at U
  have K := @hF inst ho
  linarith only [U,mul_le_mul_of_nonneg_left K (by norm_num : (0:ℝ) ≤ 2592)]

#print axioms diff
#print axioms original
end
end Arxiv.«2501.03234».ThetaCompositeAmplitudePolynomials
