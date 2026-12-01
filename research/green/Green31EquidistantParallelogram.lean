import Green31ProfileEquality

/-! # A Hamming sphere obstruction for a binary parallelogram -/

open Green31ProfileEquality Green31XorOrientations

namespace Green31EquidistantParallelogram

variable {n : ℕ}

def bitDist (a b : ZMod 2) : ℕ := if a=b then 0 else 1

def varies (a b c d : ZMod 2) : ℕ := if a=b ∧ b=c ∧ c=d then 0 else 1

def externalMismatch (a b c d z : ZMod 2) : ℕ := if a=b ∧ b=c ∧ c=d ∧ a≠z then 1 else 0

private theorem bit_pair_sum : ∀ a b c d : ZMod 2, a+b=c+d →
    bitDist a b + bitDist a c + bitDist a d + bitDist b c + bitDist b d + bitDist c d =
    4 * varies a b c d := by decide

private theorem bit_fifth_sum : ∀ a b c d z : ZMod 2, a+b=c+d →
    bitDist a z + bitDist b z + bitDist c z + bitDist d z =
    2*varies a b c d + 4*externalMismatch a b c d z := by decide

theorem hd_sum (a b : 𝔽₂ n) : hd a b = ∑ i, bitDist (a i) (b i) := by
  simp only [hd,support,Finset.card_filter,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (show ∀ x y : ZMod 2, (if x+y ≠ 0 then 1 else 0) = bitDist x y by decide) _ _

theorem four_coordinates (a b c d : 𝔽₂ n) (h : a+b=c+d) :
    hd a b + hd a c + hd a d + hd b c + hd b d + hd c d =
    4 * ∑ i, varies (a i) (b i) (c i) (d i) := by
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bit_pair_sum _ _ _ _ (congrFun h i))
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,← hd_sum] using hh

theorem fifth_coordinates (a b c d z : 𝔽₂ n) (h : a+b=c+d) :
    hd a z + hd b z + hd c z + hd d z =
    2*(∑ i, varies (a i) (b i) (c i) (d i)) +
      4*∑ i, externalMismatch (a i) (b i) (c i) (d i) (z i) := by
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => bit_fifth_sum _ _ _ _ (z i) (congrFun h i))
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,← hd_sum] using hh

theorem equidistant_fifth_dvd_four {a b c d z : 𝔽₂ n} {k : ℕ} (h : a+b=c+d)
    (h₁ : hd a b=k) (h₂ : hd a c=k) (h₃ : hd a d=k) (h₄ : hd b c=k)
    (h₅ : hd b d=k) (h₆ : hd c d=k)
    (hz₁ : hd a z=k) (hz₂ : hd b z=k) (hz₃ : hd c z=k) (hz₄ : hd d z=k) :
    4 ∣ k := by
  have hq := four_coordinates a b c d h
  have hz := fifth_coordinates a b c d z h
  refine ⟨∑ i, externalMismatch (a i) (b i) (c i) (d i) (z i),?_⟩
  omega

#print axioms equidistant_fifth_dvd_four
end Green31EquidistantParallelogram
