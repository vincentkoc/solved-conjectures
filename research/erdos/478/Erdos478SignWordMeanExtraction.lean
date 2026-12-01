import Erdos478CyclicWordMeanSquares

/-! Extract a first-moment estimate from the integer shift correlation
bounds with an explicit number of shifts. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem extract_mean (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (M : ℕ) (pm : 0<M)
    (off : let H := 2*M^2
           ∀ a∈range H,∀ b∈range H,a≠b → (H:ℤ)*shiftedSum f a b≤p) :
    (M:ℤ)*|∑ x,f x|≤p := by
  let H := 2*M^2
  let A := ∑ x,f x
  have hh : 0<(H:ℤ) := by dsimp [H];positivity
  have bound := mean_square_bound f unit H H off
  have cancel : (H:ℤ)^2*((H:ℤ)*A^2)≤(H:ℤ)^2*(2*(p:ℤ)^2) := by
    calc
      _ = (H:ℤ)*((H:ℤ)*A)^2 := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  have le := (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp cancel
  have coef : (H:ℤ)=2*(M:ℤ)^2 := by simp [H]
  have sq : ((M:ℤ)*|A|)^2≤(p:ℤ)^2 := by
    rw [coef] at le
    rw [mul_pow,sq_abs]
    nlinarith only [le]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp sq

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.extract_mean
