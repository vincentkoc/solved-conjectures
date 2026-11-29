import HosoyaHistogramPrimeClasses
import HosoyaShiftedGcdEscape

/-! A uniform bound for the prime-power obstruction to exact clipping. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Real Topology CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

theorem power_seed_count (x c M : ℕ) (mp : 0<M) :
    ((powerSeeds x c M).card:ℝ) ≤ x.primeCounting/(M.totient:ℝ)+2*M.totient*E x M := by
  let _ : NeZero M := ⟨mp.ne'⟩
  let a := (-(c:ZMod M)).val
  have lt : a<M := ZMod.val_lt _
  have eq (p : ℕ) : M∣p+c ↔ p%M=a := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,←eq_neg_iff_add_eq_zero,
      ←(ZMod.val_injective M).eq_iff,ZMod.val_natCast]
  have count : (powerSeeds x c M).card=classCount x M a := by simp only [powerSeeds,classCount,eq]
  have one := (single_le_sum (f:=fun a => |(classCount x M a:ℝ)-expectedCount x M a|)
    (fun _ _ => abs_nonneg _) (mem_range.mpr lt)).trans (residue_discrepancy x M mp)
  have ex : expectedCount x M a≤x.primeCounting/(M.totient:ℝ) := by
    unfold expectedCount
    split <;> first | rfl | positivity
  rw [count]
  linarith [le_abs_self ((classCount x M a:ℝ)-expectedCount x M a)]

def powerError (x B e : ℕ) : ℝ :=
  ∑ q∈B.primesLE,2*((q^e).totient:ℝ)*(E x (q^e)/(x.primeCounting:ℝ))

theorem power_error_limit (bv : BombieriVinogradov) (B e : ℕ) :
    Tendsto (fun x => powerError x B e) atTop (𝓝 0) := by
  have t := tendsto_finsetSum B.primesLE (fun q h => (fixed_discrepancy bv
    (pow_pos (Nat.mem_primesLE.mp h).2.pos e)).const_mul (2*((q^e).totient:ℝ)))
  simpa [powerError] using t

theorem power_sum (x B n c : ℕ) (xp : 0<x.primeCounting) :
    (∑ q∈B.primesLE,((powerSeeds x c (q^(n+1))).card:ℝ))/(x.primeCounting:ℝ) ≤
      (B.primesLE.card:ℝ)/(2:ℝ)^n+powerError x B (n+1) := by
  have pp : 0<(x.primeCounting:ℝ) := by exact_mod_cast xp
  rw [sum_div]
  calc
    _ ≤ ∑ q∈B.primesLE, (1/(2:ℝ)^n+2*((q^(n+1)).totient:ℝ)*(E x (q^(n+1))/(x.primeCounting:ℝ))) := by
      apply sum_le_sum
      intro q hq
      have qp := (Nat.mem_primesLE.mp hq).2
      have phi : (2:ℝ)^n≤((q^(n+1)).totient:ℝ) := by
        exact_mod_cast (calc
          2^n≤q^n := Nat.pow_le_pow_left qp.two_le n
          _ ≤ q^n*(q-1) := Nat.le_mul_of_pos_right _ (by have := qp.two_le;omega)
          _ = _ := (Nat.totient_prime_pow_succ qp n).symm)
      have div := div_le_div_of_nonneg_right (power_seed_count x c (q^(n+1)) (pow_pos qp.pos _)) pp.le
      have den := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^n) phi
      rw [add_div,div_right_comm (x.primeCounting:ℝ),div_self pp.ne'] at div
      linarith only [div,den,show 2*((q^(n+1)).totient:ℝ)*(E x (q^(n+1))/x.primeCounting)=
          2*((q^(n+1)).totient:ℝ)*E x (q^(n+1))/x.primeCounting by ring]
    _ = _ := by simp [sum_add_distrib,powerError,div_eq_mul_inv]

#print axioms power_seed_count
#print axioms power_error_limit
#print axioms power_sum
end
end Arxiv.«2211.10788».ShiftedGcdLaw
