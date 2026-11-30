import Green53InternalFrameMasks
import Green53GrowingRadiusQuotients

/-! # An upper bound for all quotient and frame choices -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53CriticalPairCodimension Green53ThreeZeroHammingWindow
  Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2
noncomputable local instance (n d : ℕ) : Fintype (Cube n→ₗ[F] Cube d) :=
  Fintype.ofInjective (fun Q : Cube n→ₗ[F] Cube d => (Q : Cube n→Cube d)) DFunLike.coe_injective
def word_coverage {K n : ℕ} (b : Fin K→Frame n) (d s : ℕ) : Prop :=
  ∀ Q : Cube n→ₗ[F] Cube d,Function.Surjective Q → ∃ i,∀ w,w∈(s-1) • column_alphabet Q (b i)

theorem word_rate (K n d s : ℕ) (hs : 3≤ s) :
    fail_share K n (fun b => word_coverage b d s)≤
      (4*2^(d*d+s*(s+1)*2^(d-s)):ℝ)^K*(2^d*(((s:ℝ)+1)/2^s)^K)^n := by
  classical
  let U := univ.filter fun Q : Cube n→ₗ[F] Cube d => Function.Surjective Q
  let P (Q : Cube n→ₗ[F] Cube d) (g : Frame n) := ∃ w,w∉(s-1) • column_alphabet Q g
  rw [failure_mass]
  have bad := mass_cover U (fun b : Fin K→Frame n => ¬word_coverage b d s)
    (fun Q b => ∀ i,P Q (b i)) (by
      intro b hb
      unfold word_coverage at hb
      push_neg at hb
      obtain ⟨Q,onto,small⟩ := hb
      exact ⟨Q,mem_filter.mpr ⟨mem_univ _,onto⟩,small⟩)
  let a : ℝ := ((s:ℝ)+1)/2^s
  let C : ℝ := 4*2^(d*d+s*(s+1)*2^(d-s))
  have single (Q) (hQ : Q∈U) :
      mass (fun b : Fin K→Frame n => ∀ i,P Q (b i))≤(C*a^n)^K := by
    rw [mass_trials,Fintype.card_fin]
    exact pow_le_pow_left₀ (mass_nonneg _) (incomplete_chance hs Q (mem_filter.mp hQ).2) K
  have bound : (U.card:ℝ)≤((2:ℝ)^d)^n := by exact_mod_cast U.card_le_univ.trans (quotient_count n d)
  apply (bad.trans (sum_le_sum single)).trans
  simp only [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right bound (show 0≤(C*a^n)^K by dsimp [C,a]; positivity)).trans_eq
  change (2^d)^n*(C*a^n)^K=C^K*(2^d*a^K)^n
  simp only [mul_pow,←pow_mul,Nat.mul_comm n K]
  ring

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.word_coverage
#print axioms Green53SectionMaskCodimension.word_rate
