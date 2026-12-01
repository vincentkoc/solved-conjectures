import RationalDistanceEdgeDiscriminant

/-! Uniform coefficient heights for the integral quartics attached to an edge. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

/-- The rational quartic specialization of the hyperelliptic height estimate, with a coefficient
bound H and logarithmic height on positive integer inputs. -/
def QuarticHeightEstimate (C : ℝ) : Prop :=
  ∀ a b c d e Y Z H : ℤ, 0<a → 0<Y → 1≤H →
    |a|≤H → |b|≤H → |c|≤H → |d|≤H → |e|≤H → disc₄ a b c d e≠0 →
    Z^2=a*Y^4+b*Y^3+c*Y^2+d*Y+e → Real.log (Y:ℝ) ≤ C*(H:ℝ)^12800

theorem graded_bounds {k l K : ℤ} (hk : 0<k) (hl : 0<l) (hkK : k≤K) (hlK : l≤K) :
    |coeff₄ k l|≤10*K^2 ∧ |coeff₃ k l|≤10*K^3 ∧ |coeff₂ k l|≤10*K^4 ∧
    |coeff₁ k l|≤10*K^5 ∧ |coeff₀ k l|≤10*K^6 := by
  have hK : 1≤K := by omega
  have hsum : k+l≤2*K := by omega
  have hpow : 0≤K^6 := by positivity
  unfold coeff₄ coeff₃ coeff₂ coeff₁ coeff₀
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ K^2+(2*K)^2 := by gcongr
      _ ≤ _ := by nlinarith only [sq_nonneg K]
  · have hn : -4*k*l*(k+l)≤0 := by
      calc -4*k*l*(k+l) = -(4*k*l*(k+l)) := by ring
           _ ≤ 0 := neg_nonpos.mpr (by positivity)
    rw [abs_of_nonpos hn]
    calc
      _ = 4*k*l*(k+l) := by ring
      _ ≤ 4*K*K*(2*K) := by gcongr
      _ ≤ _ := by nlinarith only [show 0≤K^3 by positivity]
  · have h₁ : 2*k^2*l^2≤2*K^2*K^2 := by gcongr
    have h₂ : 2*k*l*(k+l)^2≤2*K*K*(2*K)^2 := by gcongr
    have h₃ : 0≤2*k*l*(k+l)^2 := by positivity
    have h₄ : 0≤2*k^2*l^2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [h₁,h₂,h₃,h₄,show 0≤K^4 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 4*K^2*K^2*(2*K) := by gcongr
      _ ≤ _ := by nlinarith only [show 0≤K^5 by positivity]
  · rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ K^2*K^4+(K*K*(2*K))^2 := by gcongr
      _ ≤ _ := by nlinarith only [hpow]

theorem coefficient_bounds {k l K : ℤ} (hk : 0<k) (hl : 0<l) (hkK : k≤K) (hlK : l≤K) :
    |coeff₄ k l|≤10*K^6 ∧ |coeff₃ k l|≤10*K^6 ∧ |coeff₂ k l|≤10*K^6 ∧
    |coeff₁ k l|≤10*K^6 ∧ |coeff₀ k l|≤10*K^6 := by
  have hK : 1≤K := by omega
  obtain ⟨h₄,h₃,h₂,h₁,h₀⟩ := graded_bounds hk hl hkK hlK
  refine ⟨h₄.trans ?_,h₃.trans ?_,h₂.trans ?_,h₁.trans ?_,h₀⟩ <;>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) (by norm_num)

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.coefficient_bounds
