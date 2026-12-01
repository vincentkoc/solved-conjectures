import Green51IndependentCubicPatternCounts

/-! # integer side lengths for binary rank triples -/

open scoped Pointwise

namespace Green51TripleCubicSpectra

def Triangle (a b c : ℕ) : Prop := a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b

theorem block_counts {a b c : ℕ} (h : Triangle a b c) :
    ∃ x y z t : ℕ,t ≤ 1 ∧ a=x+y+t ∧ b=x+z+t ∧ c=y+z+t := by
  obtain ⟨ha,hb,hc⟩ := h
  refine ⟨(a+b-c)/2,(a+c-b)/2,(b+c-a)/2,(a+b+c)%2,?_,?_,?_,?_⟩ <;> omega

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.block_counts
