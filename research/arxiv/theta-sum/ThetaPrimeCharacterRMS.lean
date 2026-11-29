import ThetaConductorPolynomials
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The normalized Euclidean norm on primitive odd characters. -/
namespace Arxiv.«2501.03234».ThetaPrimeCharacterRMS
open Finset Real DirichletCharacter ThetaPrimitiveMomentLower ThetaConductorPolynomials
noncomputable section

abbrev Char (p : ℕ) := DirichletCharacter ℂ p
def vec {p : ℕ} (f : Char p → ℂ) : EuclideanSpace ℂ (good p) := WithLp.toLp 2 (fun χ => f χ.val)
def rms {p : ℕ} (f : Char p → ℂ) : ℝ := sqrt (2/(p.totient:ℝ))*‖vec f‖

theorem nonneg {p : ℕ} (f : Char p → ℂ) : 0 ≤ rms f := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)

theorem square {p : ℕ} (f : Char p → ℂ) :
    (rms f)^2=(2/(p.totient:ℝ))*(∑ χ∈good p,‖f χ‖^2) := by
  rw [rms,mul_pow,sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]
  congr 1
  exact sum_attach (good p) (fun χ => ‖f χ‖^2)

theorem distance {p : ℕ} (f g : Char p → ℂ) : |rms f-rms g| ≤ rms (fun χ => f χ-g χ) := by
  have eq : vec (fun χ => f χ-g χ)=vec f-vec g := rfl
  simp only [rms,←mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),eq]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (sqrt_nonneg _)

theorem close {p : ℕ} [Fact p.Prime] (f g : Char p → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (H : 2*(∑ χ∈good p,‖f χ-g χ‖^2) ≤ ε^2*p.totient) : |rms f-rms g| ≤ ε := by
  apply (distance f g).trans
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (Fact.out (p:=p.Prime)).pos)
  have hsq : rms (fun χ => f χ-g χ)^2 ≤ ε^2 := by
    rw [square,div_mul_eq_mul_div,div_le_iff₀ ht]
    exact H
  nlinarith only [hsq,he,nonneg (fun χ => f χ-g χ)]

theorem stable (P : Poly) : ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    rms (p:=p) (fun χ => eval χ P)=sqrt (amplitude P).re := by
  filter_upwards [ThetaConductorPolynomials.stable P] with p H
  intro inst
  have ht := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (Fact.out (p:=p.Prime)).pos)
  have eq : rms (p:=p) (fun χ => eval χ P)^2=(amplitude P).re := by
    rw [square,div_mul_eq_mul_div,div_eq_iff ht.ne',mul_comm (amplitude P).re]
    exact @H inst
  rw [←eq,sqrt_sq (nonneg _)]

#print axioms square
#print axioms distance
#print axioms stable
end
end Arxiv.«2501.03234».ThetaPrimeCharacterRMS
