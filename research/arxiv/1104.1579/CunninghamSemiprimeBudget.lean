import Mathlib

/-! Each product of two primes occurs at most twice in an ordered pair sum. -/
namespace CunninghamChain.PrivateFactors
open Finset

private def encode (v : ℕ×ℕ) : ℕ×Bool := (v.1*v.2,decide (v.1≤v.2))

private theorem encode_inj {S : Finset ℕ} (pr : ∀ p∈S, Nat.Prime p) :
    Set.InjOn encode (↑(S ×ˢ S)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
  obtain ⟨aS,bS⟩ := mem_product.mp hab
  obtain ⟨cS,dS⟩ := mem_product.mp hcd
  have prod : a*b=c*d := congrArg Prod.fst eq
  have order : (a≤b) ↔ (c≤d) := by
    have hh := congrArg Prod.snd eq
    simpa [encode] using hh
  have div : a∣c*d := prod ▸ dvd_mul_right a b
  rcases (pr a aS).dvd_mul.mp div with h|h
  · have ac := (Nat.prime_dvd_prime_iff_eq (pr a aS) (pr c cS)).mp h
    subst c
    have bd := Nat.eq_of_mul_eq_mul_left (pr a aS).pos prod
    subst d; rfl
  · have ad := (Nat.prime_dvd_prime_iff_eq (pr a aS) (pr d dS)).mp h
    subst d; rw [mul_comm c a] at prod
    have bc := Nat.eq_of_mul_eq_mul_left (pr a aS).pos prod
    subst c
    have ab : a=b := by omega
    subst b; rfl

theorem prime_pair_budget (S : Finset ℕ) {y : ℕ} (pr : ∀ p∈S, Nat.Prime p)
    (small : ∀ p∈S,p≤y) (g : ℕ→ℝ) (pos : ∀ k≥1,0≤g k) :
    ∑ p∈S, ∑ q∈S.erase p, g (p*q) ≤ 2*∑ k∈Icc 1 (y*y), g k := by
  classical
  let A := S ×ˢ S
  let T := (Icc 1 (y*y)) ×ˢ (univ : Finset Bool)
  have sub : A.image encode ⊆ T := by
    intro v h
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp pq
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pr p hp).pos (pr q hq).pos,
      Nat.mul_le_mul (small p hp) (small q hq)⟩, mem_univ _⟩
  calc
    _ ≤ ∑ p∈S, ∑ q∈S, g (p*q) := by
      refine sum_le_sum fun p hp => sum_le_sum_of_subset_of_nonneg (erase_subset p S) ?_
      intro q hq _
      exact pos _ (Nat.mul_pos (pr p hp).pos (pr q hq).pos)
    _ = ∑ v∈A.image encode, g v.1 := by
      rw [sum_image (encode_inj pr)]
      exact (sum_product S S (fun v : ℕ×ℕ => g (v.1*v.2))).symm
    _ ≤ ∑ v∈T,g v.1 := sum_le_sum_of_subset_of_nonneg sub fun v hv _ =>
      pos _ (mem_Icc.mp (mem_product.mp hv).1).1
    _ = _ := by simp [T,sum_product,two_mul,←sum_add_distrib]

#print axioms prime_pair_budget
end CunninghamChain.PrivateFactors
