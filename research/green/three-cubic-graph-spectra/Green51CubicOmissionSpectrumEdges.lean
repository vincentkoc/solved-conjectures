import Green51ClosedCubicRankSpectrum

/-! # the largest and second-largest joint omission frequencies -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

theorem zero_word (x y z : ℝ) : mix x y z 0=(1+x+y+z)/8 := by simp [mix,Green51FibreBalance.sign_zero]

theorem half_or_one {x : ℝ} (hx : x∈Weights) : x=1 ∨ x ≤ 1/2 := by
  rcases hx with hx|⟨j,rfl⟩
  · right; rw [hx]; norm_num
  · cases j with
    | zero => left; norm_num [weight]
    | succ j =>
      right
      have h := monotone_iff.mpr (show 1 ≤ j+1 by omega)
      simpa only [weight,pow_one] using h

theorem extremal_gap {P : (Fin 3 → F) → ℝ} (good : Admissible P) :
    1/8 ≤ P 0 ∧ (P 0=1/2 ∨ P 0 ≤ 3/8) := by
  obtain ⟨x,y,z,hx,hy,hz,t,rfl⟩ := good
  rw [zero_word]
  obtain ⟨xn,xb⟩ := bounds hx
  obtain ⟨yn,yb⟩ := bounds hy
  obtain ⟨zn,zb⟩ := bounds hz
  refine ⟨by linarith,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := t
  rcases half_or_one hx with rfl|x <;> rcases half_or_one hy with rfl|y <;>
    rcases half_or_one hz with rfl|z <;> norm_num at * <;> first | left; linarith | right; linarith

theorem second_value : Admissible (mix 1 (1/2) (1/2)) ∧ mix 1 (1/2) (1/2) 0=3/8 := by
  have one : (1:ℝ)∈Weights := Or.inr ⟨0,by norm_num [weight]⟩
  have half : (1/2:ℝ)∈Weights := Or.inr ⟨1,by norm_num [weight]⟩
  exact ⟨⟨1,1/2,1/2,one,half,half,by norm_num [MultiplicativeTriangle],rfl⟩,by rw [zero_word];norm_num⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.zero_word
#print axioms Green51TripleCubicSpectra.half_or_one
#print axioms Green51TripleCubicSpectra.extremal_gap
#print axioms Green51TripleCubicSpectra.second_value
