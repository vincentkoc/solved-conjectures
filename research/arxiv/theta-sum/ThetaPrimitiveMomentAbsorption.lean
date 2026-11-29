import ThetaPrimitiveMomentScale

/-! Absorption of the off-diagonal and truncation errors at the chosen cutoff. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveMomentAbsorption

theorem absorb {x D N L : ℝ} (hx : 1024 ≤ x) (_hD : 0 ≤ D) (hDx : D ≤ x^2)
    (hN : 0 < N) (hn : x^16 ≤ 2*N) (hn' : N ≤ x^16) (hL : 0 ≤ L) (hl : L ≤ x) :
    16*D*N^2*L^4+72*L^2*(2+4*x^128*L/N+16*L^2) ≤ x^120 := by
  have x₁ : 1 ≤ x := by linarith
  have x₀ : 0 ≤ x := by linarith
  have l2 := pow_le_pow_left₀ hL hl 2
  have x2 := pow_le_pow_right₀ x₁ (by decide : 2 ≤ 113)
  have x113 : 1 ≤ x^113 := one_le_pow₀ x₁
  have e : 4*x^128*L/N ≤ 8*x^113 := by
    apply (div_le_iff₀ hN).2
    calc
      4*x^128*L ≤ 4*x^128*x := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (4*x^113)*x^16 := by ring
      _ ≤ (4*x^113)*(2*N) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  have v : 2+4*x^128*L/N+16*L^2 ≤ 26*x^113 := by linarith only [e,l2,x2,x113]
  have f : 16*D*N^2*L^4 ≤ 16*x^38 := by
    calc
      _ ≤ 16*x^2*(x^16)^2*x^4 := by gcongr
      _ = _ := by ring
  have g : 72*L^2*(2+4*x^128*L/N+16*L^2) ≤ 1872*x^115 := by
    calc
      _ ≤ 72*x^2*(26*x^113) := by gcongr
      _ = _ := by ring
  have x38 := pow_le_pow_right₀ x₁ (by decide : 38 ≤ 115)
  have big : (1888:ℝ) ≤ x^5 := (by norm_num : (1888:ℝ) ≤ 1024^5).trans
    (pow_le_pow_left₀ (by norm_num) hx 5)
  calc
    _ ≤ 1888*x^115 := by linarith only [f,g,x38]
    _ ≤ x^5*x^115 := mul_le_mul_of_nonneg_right big (by positivity)
    _ = _ := by ring

#print axioms absorb
end Arxiv.«2501.03234».ThetaPrimitiveMomentAbsorption
