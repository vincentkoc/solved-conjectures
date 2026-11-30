import WoodallResidueCounts
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # Finite sets of large primes with small coprimality density -/

open Finset
namespace WoodallPrimes.ResidueDistribution

def modulus (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, (p:ℕ)

theorem modulus_pos (P : Finset Nat.Primes) : 0 < modulus P :=
  prod_pos fun p _ => p.prop.pos

theorem modulus_ratio (P : Finset Nat.Primes) :
    ((modulus P).totient:ℝ)/modulus P = ∏ p ∈ P, (1-1/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p S hp ih =>
    have hcop : (p:ℕ).Coprime (modulus S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes p.prop q.prop).mpr
      exact fun h => hp (Subtype.ext h ▸ hq)
    have hprod : modulus (insert p S) = (p:ℕ)*modulus S := prod_insert hp
    have hpn : ((p:ℕ).totient:ℝ)=(p:ℝ)-1 := by
      rw [Nat.totient_prime p.prop,Nat.cast_sub p.prop.one_le,Nat.cast_one]
    rw [hprod,Nat.totient_mul hcop,Nat.cast_mul,Nat.cast_mul,prod_insert hp,← ih,hpn]
    have hb : (p:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have hm : (modulus S:ℝ) ≠ 0 := by exact_mod_cast (modulus_pos S).ne'
    field_simp

theorem large_tail (F : Finset Nat.Primes) (T : ℝ) :
    ∃ P : Finset Nat.Primes, Disjoint P F ∧ T < ∑ p ∈ P, 1/(p:ℝ) := by
  let w := fun p : Nat.Primes => 1/(p:ℝ)
  have hpos (p : Nat.Primes) : 0 ≤ w p := by dsimp [w]; positivity
  obtain ⟨S,hS⟩ : ∃ S : Finset Nat.Primes, T+(∑ p ∈ F,w p) < ∑ p ∈ S,w p := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le hpos h)
  refine ⟨S \ F,disjoint_sdiff_self_left,?_⟩
  have hsplit := sum_sdiff (inter_subset_left (s₁:=S) (s₂:=F)) (f:=w)
  have he : S \ (S ∩ F) = S \ F := by ext; simp
  rw [he] at hsplit
  have hi := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁:=S) (s₂:=F))
    (fun p _ _ => hpos p)
  change T < ∑ p ∈ S \ F, w p
  linarith

theorem thin_modulus (F : Finset Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Finset Nat.Primes, Disjoint P F ∧ ((modulus P).totient:ℝ)/modulus P < ε := by
  obtain ⟨P,hP,hT⟩ := large_tail F (-Real.log ε)
  refine ⟨P,hP,?_⟩
  rw [modulus_ratio]
  calc
    _ ≤ ∏ p ∈ P, Real.exp (-(1/(p:ℝ))) := by
      apply prod_le_prod
      · intro p _
        have hh : (1:ℝ) ≤ p := by exact_mod_cast p.prop.one_le
        exact sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hh)).mpr hh)
      · intro p _
        linarith only [Real.add_one_le_exp (-(1/(p:ℝ)))]
    _ = Real.exp (-(∑ p ∈ P, 1/(p:ℝ))) := by rw [← Real.exp_sum,Finset.sum_neg_distrib]
    _ < ε := by rw [← Real.exp_log he]; exact Real.exp_lt_exp.mpr (by linarith)

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.modulus_pos
#print axioms WoodallPrimes.ResidueDistribution.modulus_ratio
#print axioms WoodallPrimes.ResidueDistribution.large_tail
#print axioms WoodallPrimes.ResidueDistribution.thin_modulus
