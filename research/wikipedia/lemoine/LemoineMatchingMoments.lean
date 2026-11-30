import LemoineDyadicFirstMoment
import LemoinePositiveDensityScale

/-! # Matching moment scales for representations by two primes -/

open Finset Filter Real
namespace Lemoine.RepresentationCounts

noncomputable def momentConstant : ℝ := 33^4*(2*162^2*exp 30)

noncomputable def weight (X n : ℕ) : ℝ :=
  ((balancedWitnesses X n).card:ℝ)*(log (2*(X:ℝ)))^2

theorem matching_moments : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^2 ≤ 1024*∑ n ∈ oddInterval X,weight X n ∧
    (∑ n ∈ oddInterval X, (weight X n)^2) ≤ momentConstant*(X:ℝ)^3 := by
  filter_upwards [dyadic_first_moment,eventually_ge_atTop (2^32:ℕ)] with X first large
  obtain ⟨z,hz,cut,lower,_,logs⟩ := sieve_scale large
  have xp : 0<X := (by decide : 0<2^32).trans_le large
  have lp : 0 ≤ log (2*(X:ℝ)) := log_nonneg (by
    have : (1:ℝ)≤X := by exact_mod_cast xp
    linarith)
  have point (n : ℕ) : weight X n^2 ≤
      33^4*(((largeWitnesses n z).card:ℝ)*(log ((z:ℝ)+1))^2)^2 := by
    let R : ℝ := (largeWitnesses n z).card
    have cards : ((balancedWitnesses X n).card:ℝ) ≤ R := by
      dsimp only [R]
      exact_mod_cast card_le_card (balanced_subset cut n)
    have h := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) cards 2)
      (pow_le_pow_left₀ lp logs 4) (by positivity) (sq_nonneg R)
    dsimp [weight]
    calc
      _ = ((balancedWitnesses X n).card:ℝ)^2*(log (2*(X:ℝ)))^4 := by ring
      _ ≤ _ := h
      _ = _ := by dsimp [R]; ring
  refine ⟨?_,?_⟩
  · dsimp only [weight]
    rw [←sum_mul]
    exact first.trans_eq (by ring)
  · have sub : oddInterval X ⊆ Ioc X (2*X) := filter_subset ..
    have inside := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ ↦
      sq_nonneg (((largeWitnesses n z).card:ℝ)*(log ((z:ℝ)+1))^2))
    have b := (sum_le_sum (fun n (_ : n ∈ oddInterval X) ↦ point n))
    rw [←mul_sum] at b
    have est := dyadic_second_moment X z xp hz lower
    apply (b.trans (mul_le_mul_of_nonneg_left (inside.trans est) (by norm_num))).trans_eq
    dsimp [momentConstant]; ring

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.matching_moments
