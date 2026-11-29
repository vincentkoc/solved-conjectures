import Mathlib

/-! Count the variance of a family of divisibility tests from the two
aggregate errors for singleton residues and pairs of distinct residues. -/
namespace CunninghamChain.PrivateFactors
open Finset
noncomputable section

def indicator {α β : Type*} (test : α → β → Prop) [DecidableRel test] (p : α) (q : β) : ℝ :=
  if test p q then 1 else 0

theorem variance_bound {α β : Type*} [DecidableEq β] (P : Finset α) (S : Finset β)
    (test : α → β → Prop) [DecidableRel test] (w : β → ℝ) (B : ℝ)
    (pos : ∀ q ∈ S, 0 ≤ w q)
    (single : |(∑ p ∈ P, ∑ q ∈ S, indicator test p q) -
      P.card * ∑ q ∈ S, w q| ≤ B)
    (pairs : |(∑ p ∈ P, ∑ q ∈ S, ∑ r ∈ S.erase q, indicator test p q * indicator test p r) -
      P.card * ∑ q ∈ S, ∑ r ∈ S.erase q, w q * w r| ≤ 2*B) :
    ∑ p ∈ P, ((∑ q ∈ S, indicator test p q) - ∑ q ∈ S, w q)^2 ≤
      P.card*(∑ q ∈ S, w q)+(3+2*(∑ q ∈ S, w q))*B := by
  let z (p : α) := ∑ q ∈ S, indicator test p q
  let μ := ∑ q ∈ S, w q
  let J (p : α) := ∑ q ∈ S, ∑ r ∈ S.erase q, indicator test p q * indicator test p r
  let K := ∑ q ∈ S, ∑ r ∈ S.erase q, w q * w r
  have expand (g : β → ℝ) : (∑ q ∈ S, g q)^2 =
      (∑ q ∈ S, g q ^ 2) + ∑ q ∈ S, ∑ r ∈ S.erase q, g q*g r := by
    rw [sq, sum_mul, ←sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    rw [mul_sum,sq,add_comm]
    exact (sum_erase_add S (fun r => g q*g r) hq).symm
  have zs (p : α) : (z p)^2 = z p + J p := by
    dsimp [z,J]
    rw [expand]
    congr 1
    apply sum_congr rfl
    intro q _
    simp [indicator]
  have ks : K ≤ μ^2 := by
    rw [show μ^2 = (∑ q ∈ S,w q^2)+K from expand w]
    have h : 0≤∑ q ∈ S,w q^2 := sum_nonneg fun q _ => sq_nonneg _
    linarith
  have mu : 0 ≤ μ := sum_nonneg pos
  have nn : 0 ≤ (P.card:ℝ) := by positivity
  have h1 := (abs_le.mp single).2
  have h2 := (abs_le.mp single).1
  have h3 := (abs_le.mp pairs).2
  change (∑ p ∈ P, z p) - P.card*μ ≤ B at h1
  change -B ≤ (∑ p ∈ P, z p) - P.card*μ at h2
  change (∑ p ∈ P, J p) - P.card*K ≤ 2*B at h3
  change ∑ p ∈ P,(z p-μ)^2 ≤ P.card*μ+(3+2*μ)*B
  simp_rw [sub_sq,zs]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left ks nn, mul_le_mul_of_nonneg_left h2 mu]

#print axioms variance_bound
end
end CunninghamChain.PrivateFactors
