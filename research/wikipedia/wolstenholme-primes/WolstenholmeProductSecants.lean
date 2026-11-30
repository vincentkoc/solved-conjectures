import WolstenholmePairedBinomial
import FormalConjectures.Wikipedia.WolstenholmePrime

/-! A common first coefficient controls every divided difference in the binomial row. -/
namespace WolstenholmePrime.BinomialRows
open Finset

theorem product_secants (d : ℕ → ℤ) (K : ℤ) (h : ℕ) :
    ∃ c : ℤ, ∀ x y : ℤ, ∃ t : ℤ,
      (∏ i ∈ range h, (d i+K*x)) - (∏ i ∈ range h, (d i+K*y)) =
        (x-y)*(K*c+K^2*t) := by
  induction h with
  | zero => exact ⟨0,fun x y => ⟨0,by simp⟩⟩
  | succ h ih =>
    obtain ⟨c,rec⟩ := ih
    let P (z : ℤ) := ∏ i ∈ range h, (d i+K*z)
    refine ⟨d h*c+P 0,?_⟩
    intro x y
    obtain ⟨t,ht⟩ := rec x y
    obtain ⟨s,hs⟩ := rec y 0
    change P x-P y=(x-y)*(K*c+K^2*t) at ht
    change P y-P 0=(y-0)*(K*c+K^2*s) at hs
    refine ⟨d h*t+x*c+K*x*t+y*(c+K*s),?_⟩
    rw [prod_range_succ,prod_range_succ]
    change P x*(d h+K*x)-P y*(d h+K*y)=_
    linear_combination (d h+K*x)*ht + K*(x-y)*hs

theorem original_test (p : ℕ) : WolstenholmePrime.IsWolstenholmePrime p ↔
    7<p ∧ p.Prime ∧ row p 1 ≡ 1 [MOD p^4] := by rfl

theorem original_type : (type_of% @WolstenholmePrime.wolstenholme_prime_infinite) =
    ({p : ℕ | 7<p ∧ p.Prime ∧ row p 1 ≡ 1 [MOD p^4]}.Infinite) := rfl

#print axioms WolstenholmePrime.BinomialRows.product_secants
#print axioms WolstenholmePrime.BinomialRows.original_test
#print axioms WolstenholmePrime.BinomialRows.original_type

end WolstenholmePrime.BinomialRows
