import CunninghamPrimeSieveProductMass

/-! Above the exceptional primes an exact root count gives the upper density
with the complementary Mertens product. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Real
noncomputable section

def mertensProduct (z : ℕ) : ℝ := ∏ q∈z.primesLE,(1-1/(q:ℝ))⁻¹

theorem mertens_pos (z : ℕ) : 0 < mertensProduct z := by
  apply prod_pos
  intro q h
  have qp : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr qp))

theorem equal_width_product {H Z k : ℕ} (hz : H ≤ Z) (wide : 2*k ≤ H)
    (a : ℕ → ℕ) (count : ∀ q∈Z.primesLE \ H.primesLE, a q=k) :
    (∏ q∈Z.primesLE \ H.primesLE,(1-(a q:ℝ)/q.totient)) ≤
      (mertensProduct H/mertensProduct Z)^k := by
  classical
  let T := Z.primesLE \ H.primesLE
  have prime {q} (h : q∈T) := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  have large {q} (h : q∈T) : H<q := lt_of_not_ge (fun le =>
    (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le,prime h⟩))
  have point (q) (h : q∈T) : 1-(a q:ℝ)/q.totient ≤ (1-1/(q:ℝ))^k := by
    have p : (1:ℝ)<q := by exact_mod_cast (prime h).one_lt
    rw [count q h,Nat.totient_prime (prime h),Nat.cast_sub (prime h).one_lt.le,Nat.cast_one]
    have comp := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) k) (by linarith : 0<(q:ℝ)-1)
      (by linarith : (q:ℝ)-1 ≤ q)
    have inv : 1/(q:ℝ) < 1 := (div_lt_one (by linarith)).mpr p
    have bern := one_add_mul_le_pow (show -(2:ℝ) ≤ -(1/(q:ℝ)) by linarith) k
    rw [←sub_eq_add_neg] at bern
    have lin : (k:ℝ)*(1/(q:ℝ)) = k/q := by ring
    linarith only [comp,bern,lin]
  have nn (q) (h : q∈T) : 0 ≤ 1-(a q:ℝ)/q.totient := by
    rw [count q h]
    apply sub_nonneg.mpr ((div_le_one (by exact_mod_cast Nat.totient_pos.mpr (prime h).pos)).mpr ?_)
    exact_mod_cast (show k ≤ q.totient by have := large h; rw [Nat.totient_prime (prime h)];omega)
  have pr := prod_le_prod nn point
  rw [prod_pow] at pr
  refine pr.trans_eq (congrArg (·^k) ?_)
  let f (q : ℕ) : ℝ := 1-1/(q:ℝ)
  have sub : H.primesLE ⊆ Z.primesLE := Nat.primesLE_mono hz
  have whole := prod_sdiff (f:=f) sub
  have pos (Y : ℕ) : 0 < ∏ q∈Y.primesLE,f q := by
    apply prod_pos
    intro q h
    have p : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr p)
  change (∏ q∈T,f q)= (∏ q∈H.primesLE,(f q)⁻¹)/(∏ q∈Z.primesLE,(f q)⁻¹)
  rw [prod_inv_distrib,prod_inv_distrib,inv_div_inv]
  exact (eq_div_iff (pos H).ne').mpr whole

#print axioms equal_width_product
end
end CunninghamChain.PrimeModulusSieve
