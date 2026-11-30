import BunyakovskyLocalProduct
import SternMertensProduct
import research.arxiv.«1104.1579».CunninghamBrunLowerSieve

/-! # A uniform Euler-product estimate for polynomial sieving -/

open Finset Real
namespace Bunyakovsky.AlmostPrimeValues

private theorem reciprocal_square_tail (H Z : ℕ) (hH : 0 < H) (hZ : H ≤ Z) :
    ∑ p ∈ Ioc H Z, 1/(p:ℝ)^2 ≤ 1/(H:ℝ)-1/(Z:ℝ) := by
  induction Z, hZ using Nat.le_induction with
  | base => simp
  | succ Z hZ ih =>
    rw [sum_Ioc_succ_top hZ]
    have hz : (0:ℝ) < Z := by exact_mod_cast (hH.trans_le hZ)
    push_cast
    have step : 1/((Z:ℝ)+1)^2 ≤ 1/(Z:ℝ)-1/((Z:ℝ)+1) := by
      field_simp
      nlinarith
    linarith

private theorem deficit_product {ι : Type*} (P : Finset ι) (r : ι → ℝ)
    (h : ∀ p ∈ P, 0 ≤ r p ∧ r p ≤ 1) :
    1-(∑ p ∈ P,r p) ≤ ∏ p ∈ P, (1-r p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have hr := h p (mem_insert_self ..)
    have hs := ih (fun q hq ↦ h q (mem_insert_of_mem hq))
    have non := sum_nonneg (fun q hq ↦ (h q (mem_insert_of_mem hq)).1)
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr.2))
    nlinarith [mul_nonneg hr.1 non]

/-- Over any subcollection of the primes above 4d², the product of the
quadratic corrections is at least 1/2. -/
theorem correction_product (P : Finset ℕ) (d H Z : ℕ) (hH : 0 < H) (hD : 4*d^2 ≤ H)
    (hP : P ⊆ Ioc H Z) :
    (1/2:ℝ) ≤ ∏ p ∈ P, (1-2*(d:ℝ)^2*(p:ℝ)⁻¹^2) := by
  by_cases hz : H ≤ Z
  · let r (p : ℕ) : ℝ := 2*(d:ℝ)^2*(p:ℝ)⁻¹^2
    have hs : ∑ p ∈ P, 1/(p:ℝ)^2 ≤ 1/(H:ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)).trans
        ((reciprocal_square_tail H Z hH hz).trans (sub_le_self _ (by positivity)))
    have hb : ∑ p ∈ P, r p ≤ 1/2 := by
      have hH' : (0:ℝ) < H := by exact_mod_cast hH
      have hh : 4*(d:ℝ)^2 ≤ H := by exact_mod_cast hD
      have Hsum := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(d:ℝ)^2)
      have bound : 2*(d:ℝ)^2*(1/(H:ℝ)) ≤ 1/2 := by
        field_simp; linarith
      simpa [r,mul_sum,one_div] using Hsum.trans bound
    apply le_trans (by linarith : (1/2:ℝ) ≤ 1-(∑ p ∈ P, r p)) (deficit_product P r ?_)
    intro p hp
    have single : r p ≤ ∑ i ∈ P, r i := single_le_sum (fun i _ ↦ by dsimp [r]; positivity) hp
    exact ⟨by dsimp [r]; positivity,by linarith⟩
  · have h : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (hP hp)
      omega
    norm_num [h]

open CunninghamChain.BrunBlocks

/-- For at most d forbidden classes at each prime, the finite product loses
at most d powers of the logarithm. -/
theorem sieve_product_lower (B : (p : ℕ) → Finset (ZMod p)) (P : Finset ℕ) (d H Z : ℕ)
    (hH : 0 < H) (hD : 4*d^2 ≤ H) (h2 : 2*d ≤ H) (hZ : 1 ≤ Z)
    (hP : ∀ p ∈ P, p.Prime ∧ H < p ∧ p ≤ Z)
    (hB : ∀ p ∈ P, (B p).card ≤ d) :
    (Real.exp (-4)/(1+Real.log (Z+1)))^d / 2 ≤ ∏ p ∈ P, (1-density B p) := by
  let A (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
  let C (p : ℕ) : ℝ := 1-2*(d:ℝ)^2*(p:ℝ)⁻¹^2
  have bounds (p : ℕ) (hp : p.Prime) : 0 ≤ A p ∧ A p ≤ 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)),sub_le_self _ (by positivity)⟩
  have sub : P ⊆ (Z+1).primesBelow := fun p hp =>
    Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (hP p hp).2.2,(hP p hp).1⟩
  have mertens := SternPrime.QuadraticSieve.prime_product_lower (k:=Z+1) (by omega)
  push_cast at mertens
  have main : exp (-4)/(1+log (Z+1)) ≤ ∏ p ∈ P, A p := mertens.trans
    (prod_le_prod_of_subset_of_le_one sub (fun p hp ↦ (bounds p (Nat.prime_of_mem_primesBelow hp)).1)
      (fun p hp _ ↦ (bounds p (Nat.prime_of_mem_primesBelow hp)).2))
  have corr := correction_product P d H Z hH hD (fun p hp ↦ mem_Ioc.mpr (hP p hp).2)
  have local' (p : ℕ) (hp : p ∈ P) :
      0 ≤ C p ∧ A p^d*C p ≤ 1-density B p := by
    obtain ⟨pr,lo,_⟩ := hP p hp
    have pos : (0:ℝ) < p := by exact_mod_cast pr.pos
    have one : (1:ℝ) ≤ p := by exact_mod_cast pr.one_le
    have dx : 2*(d:ℝ) ≤ p := by exact_mod_cast h2.trans lo.le
    have dd : 4*(d:ℝ)^2 ≤ p := by exact_mod_cast hD.trans lo.le
    have sm : (d:ℝ)*(p:ℝ)⁻¹ ≤ 1/2 := by rw [← div_eq_mul_inv]; apply (div_le_iff₀ pos).mpr; linarith
    refine ⟨?_,?_⟩
    · dsimp [C]; field_simp
      nlinarith [mul_nonneg pos.le (sub_nonneg.mpr one),sq_nonneg (d:ℝ)]
    · apply (local_mertens_correction d (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ one) sm).trans
      exact sub_le_sub_left (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by exact_mod_cast hB p hp) pos.le) _
  have all := prod_le_prod (s:=P) (fun p hp ↦ mul_nonneg (pow_nonneg (bounds p (hP p hp).1).1 d)
    (local' p hp).1) (fun p hp ↦ (local' p hp).2)
  rw [prod_mul_distrib,Finset.prod_pow] at all
  have lpos : 0 ≤ log ((Z:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Z])
  have non : 0 ≤ exp (-4)/(1+log (Z+1:ℝ)) := by positivity
  apply le_trans _ all
  rw [div_eq_mul_one_div]
  exact mul_le_mul (pow_le_pow_left₀ non main d) corr (by norm_num) (pow_nonneg (non.trans main) _)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.correction_product
#print axioms Bunyakovsky.AlmostPrimeValues.sieve_product_lower
