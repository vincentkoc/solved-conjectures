import Green84FiniteParityLagBound
import Green84HarmonicLagWindows
import Green84LiteralParityTests

/-! Parity-restricted lag tests for the signs, indexing and fourth moment
in the Littlewood and Golay variants of Green 84. -/

open Finset Real Green84 Green84ParityCovariance Green84SignedLagSections Green84LiteralParityTests
open Green84WindowOrthogonality Green84HarmonicLagWindows Green84FiniteParityLagBound

namespace Green84LittlewoodLagWindows

noncomputable def corr (N : ℕ) (f : ℕ → ℤ) (d p : ℕ) := sectionLag (Icc 1 N) (coeff f) d p

theorem weighted {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) (D : Finset ℕ) (b : ℕ → ℝ)
    (p : ℕ) (hp : p < 2) (odd : ∀ d∈D, Odd d) :
    let L := mean (fun x => |sine D b x|)
    |2*∑ d ∈ D,b d*corr N f d p| ≤ L*N+√(((∑ d ∈ D,(b d)^2)-L^2)*(fourth N f-(N:ℝ)^2)) := by
  simpa only [test,corr,sign_energy hf,fourth_eq] using
    bound (Icc 1 N) D (coeff f) b p hp odd

theorem harmonic {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) (m p : ℕ) (hp : p < 2) :
    let H := (2/π)*∑ j ∈ range m,1/(2*(j:ℝ)+1)
    |2*∑ j ∈ range m,corr N f (2*j+1) p| ≤ H*N+√(((m:ℝ)-H^2)*(fourth N f-(N:ℝ)^2)) := by
  have h := weighted hf (window m) (fun _ => 1) p hp (odd_window m)
  have card : (window m).card=m := by rw [window,card_image_of_injective _ injective_mode,card_range]
  simpa [harmonic_mass,sum_window,mode,card] using h

theorem individual {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) {d : ℕ} (hd : Odd d)
    (p : ℕ) (hp : p < 2) : |2*corr N f d p| ≤
      (2/π)*N+√((1-(2/π)^2)*(fourth N f-(N:ℝ)^2)) := by
  have pos : 0 < d := by obtain ⟨j,rfl⟩ := hd; omega
  have h := weighted hf {d} (fun _ => 1) p hp (by simpa using hd)
  simpa [single_mass pos] using h

theorem normalized {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) (hN : 0 < N)
    {η : ℝ} (hη : fourth N f ≤ (1+η)*(N:ℝ)^2) {d : ℕ} (hd : Odd d) (p : ℕ) (hp : p < 2) :
    |2*corr N f d p| / N ≤ 2/π+√((1-(2/π)^2)*η) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have frac : 2/π ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have v : 0 ≤ 1-(2/π)^2 := by nlinarith [div_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le]
  have q : fourth N f-(N:ℝ)^2 ≤ η*(N:ℝ)^2 := by linarith only [hη]
  have dom := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left q v)
  rw [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg (N:ℝ)),Real.sqrt_sq hn.le] at dom
  apply (div_le_iff₀ hn).2
  linarith only [individual hf hd p hp,dom]

end Green84LittlewoodLagWindows
