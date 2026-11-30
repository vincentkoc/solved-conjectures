import GoormaghtighHalfBinomial

/-! # Quantitative separation at a common power-of-four denominator -/

namespace Goormaghtigh.OddLength

/-- Different odd lengths give rational truncations at least a full grid step apart. -/
theorem truncation_gap {k l : ℕ} (lt : l<k) (x y : ℕ) :
    1 ≤ (4:ℚ)^k * |truncation x k-truncation y l| := by
  obtain ⟨a,ha⟩ := four_power_denominator x k
  obtain ⟨b,hb⟩ := four_power_denominator y l
  let c := b*4^(k-l)
  have prod : (4:ℚ)^l*4^(k-l)=4^k := by rw [←pow_add]; congr 1; omega
  have ex : (4:ℚ)^k*truncation x k=a := by rw [ha]; field_simp
  have ey : (4:ℚ)^k*truncation y l=c := by rw [hb,←prod];dsimp [c];push_cast;field_simp
  have ne : a ≠ c := by
    intro eq
    apply truncation_ne lt x y
    apply mul_left_cancel₀ (show (4:ℚ)^k≠0 by positivity)
    rw [ex,ey,eq]
  have sep : (1:ℚ) ≤ |(a:ℚ)-c| := by
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · have v : (a:ℚ)+1≤c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)];linarith
    · have v : (c:ℚ)+1≤a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)];linarith
  rwa [←abs_of_nonneg (show (0:ℚ)≤4^k by positivity),←abs_mul,mul_sub,ex,ey]

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.truncation_gap
