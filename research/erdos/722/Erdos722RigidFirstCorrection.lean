import Erdos722FixedPathInvolutions

/-! # The first correction for rigid fixed-path Steiner systems has negative sign -/
namespace Erdos722.PathTransport
open Finset Filter Topology QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem correction_identity {A B C G T H : ℕ} (split : A+B=C)
    (wide : T≤C*G) (pos : 0<H) :
    ((T:ℝ)-(A*G:ℕ))/(H:ℝ)=2*(((B*G:ℕ):ℝ)/(2*(H:ℝ)))-((C*G-T:ℕ):ℝ)/H := by
  have nz : (H:ℝ)≠0 := (Nat.cast_pos.mpr pos).ne'
  rw [Nat.cast_sub wide]
  subst C
  push_cast
  field_simp
  ring

/-- In the normalization of Burnside's sum, the rigid count falls below the
identity contribution by asymptotically one hyperplane term. -/
theorem asymmetric_first_correction :
    Tendsto (fun k : ℕ =>
      ((55296^blockNumber (2^((k+2)+1)):ℕ)-
        (((asymmetricClasses (k+2) (by omega)).card*4^(2^((k+2)+1)):ℕ):ℝ))/hyperplaneTerm (k+2))
      atTop (𝓝 1) := by
  have eq (k : ℕ) :
      ((55296^blockNumber (2^((k+2)+1)):ℕ)-
        (((asymmetricClasses (k+2) (by omega)).card*4^(2^((k+2)+1)):ℕ):ℝ))/hyperplaneTerm (k+2)=
      2*normalizedSymCount (k+2) (symmetricClasses (k+2) (by omega)).card-
      (((fillingClasses ((k+2)+1) (by omega)).card*4^(2^((k+2)+1))-
        55296^blockNumber (2^((k+2)+1)) : ℕ) : ℝ) / (hyperplaneTerm (k+2):ℝ) := by
    have value := class_decomposition (k+2) (by omega)
    apply correction_identity (asymmetric_decomposition (q:=k+2) (by omega)) _ (plane_term_positive _)
    omega
  have h := (symmetric_class_limits.2.1.const_mul (2:ℝ)).sub first_correction_limit
  change Tendsto (fun k : ℕ => 2*normalizedSymCount (k+2) (symmetricClasses (k+2) (by omega)).card-
    (((fillingClasses ((k+2)+1) (by omega)).card*4^(2^((k+2)+1))-
      55296^blockNumber (2^((k+2)+1)) : ℕ) : ℝ)/hyperplaneTerm (k+2)) atTop (𝓝 (2*1-1)) at h
  simp_rw [eq]
  simpa only [show (2:ℝ)*1-1=1 by norm_num] using h

#print axioms asymmetric_first_correction
end
end Erdos722.PathTransport
