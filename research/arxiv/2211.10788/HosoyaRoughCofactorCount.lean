import HosoyaShiftedPrimePairSieve
import HosoyaShiftedPrimeMultiple
import HosoyaRoughHarmonicWeight

/-! Sum the upper sieve for either sign over the large prime factors at one cofactor. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

private theorem localWeight_le {K k z : ℕ} (hk : 0<k) (hkK : k≤K) (hK : 4≤K) :
    let E := z.primesLE.filter (fun p => p≤4 ∨ p∣k)
    (∏ p∈E,(1-1/(p:ℝ))⁻¹)^2 ≤ 25 * cofactorWeight K k := by
  classical
  let E := z.primesLE.filter (fun p => p≤4 ∨ p∣k)
  let A (p : ℕ) : ℝ := if p≤4 then 5 else 1
  let B (p : ℕ) : ℝ := 1 + if p∣k then 8/(p:ℝ) else 0
  have oneA (p : ℕ) : 1 ≤ A p := by unfold A;split <;> norm_num
  have oneB (p : ℕ) : 1 ≤ B p := by unfold B;apply le_add_of_nonneg_right;split <;> positivity
  have sub : E ⊆ K.primesLE := by
    intro q mem
    obtain ⟨qp, small|div⟩ := mem_filter.mp mem
    · exact Nat.mem_primesLE.mpr ⟨small.trans hK,Nat.prime_of_mem_primesLE qp⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hk div).trans hkK,Nat.prime_of_mem_primesLE qp⟩
  have point (p : ℕ) (mem : p∈E) : ((1-1/(p:ℝ))⁻¹)^2 ≤ A p*B p := by
    have qp : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primesLE (sub mem)).two_le
    have nn : 0 < (p:ℝ) := by linarith
    have d : 0 < (p:ℝ)-1 := by linarith
    have base : ((1-1/(p:ℝ))⁻¹)^2 ≤ 1+8/(p:ℝ) := by
      rw [show (1-1/(p:ℝ))⁻¹=(p:ℝ)/(p-1) by field_simp]
      rw [div_pow,div_le_iff₀ (by positivity)]
      field_simp
      nlinarith only [sq_nonneg ((p:ℝ)-2),qp]
    by_cases sm : p≤4
    · rw [show A p=5 from if_pos sm]
      have : 8/(p:ℝ) ≤ 4 := (div_le_iff₀ nn).mpr (by linarith)
      linarith only [base,this,oneB p]
    · have dv := (mem_filter.mp mem).2.resolve_left sm
      simpa [A,B,sm,dv] using base
  have short : ∏ p∈K.primesLE,A p ≤ 25 := by
    change (∏ p∈K.primesLE, if p≤4 then (5:ℝ) else 1) ≤ 25
    rw [←prod_filter,prod_const]
    have sub' : K.primesLE.filter (·≤4) ⊆ (4:ℕ).primesLE :=
      fun p h => Nat.mem_primesLE.mpr ⟨(mem_filter.mp h).2,Nat.prime_of_mem_primesLE (mem_filter.mp h).1⟩
    have size := card_le_card sub'
    rw [show (4:ℕ).primesLE.card=2 by decide] at size
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5) size).trans_eq (by norm_num)
  change (∏ p∈E,(1-1/(p:ℝ))⁻¹)^2 ≤ _
  calc
    _ = ∏ p∈E,((1-1/(p:ℝ))⁻¹)^2 := (prod_pow ..).symm
    _ ≤ ∏ p∈E,A p*B p := prod_le_prod (fun _ _ => sq_nonneg _) point
    _ ≤ ∏ p∈K.primesLE,A p*B p := prod_le_prod_of_subset_of_one_le sub
      (fun p _ => mul_nonneg (zero_le_one.trans (oneA p)) (zero_le_one.trans (oneB p)))
      (fun p _ _ => one_le_mul_of_one_le_of_one_le (oneA p) (oneB p))
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right short (prod_nonneg (fun p _ => zero_le_one.trans (oneB p)))


theorem large_shift_factor_bound {Z T K k z : ℕ} (hk : 0<k) (hkK : k≤K) (hK : 4≤K)
    (hz : 1<z) (ht : z+1≤T) (hy : (z^8)^4 ≤ Z/k+1) :
    ((largeShiftFactors Z T k).card:ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
      300*cofactorWeight K k*(Z/k+1:ℕ) := by
  classical
  let N := Z/k+1
  let A (sign : Bool) := (range N).filter (fun n => z<n ∧ n.Prime ∧ z<shifted sign k n ∧
    (shifted sign k n).Prime)
  let E := z.primesLE.filter (fun p => p≤4 ∨ p∣k)
  have LE := localWeight_le (z:=z) hk hkK hK
  have bound (sign : Bool) : ((A sign).card:ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
      6*(25*cofactorWeight K k)*N :=
    (shifted_prime_pair_sieve sign k z N hk hz hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left LE (by norm_num)) (by positivity))
  have both : largeShiftFactors Z T k ⊆ A true ∪ A false := by
    intro q mem
    obtain ⟨bounded,large,h⟩ := mem_filter.mp mem
    obtain ⟨small,qp⟩ := Nat.mem_primesLE.mp bounded
    have rg : q ∈ range N := mem_range.mpr (by dsimp [N];omega)
    have low : q ≤ k*q := Nat.le_mul_of_pos_left q hk
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨rg,by omega,qp,by simp [shifted];omega,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨rg,by omega,qp,by simp [shifted];omega,h⟩)
  have card : ((largeShiftFactors Z T k).card:ℝ) ≤ (A true).card + ((A false).card:ℝ) := by
    exact_mod_cast (card_le_card both).trans (card_union_le ..)
  have count := mul_le_mul_of_nonneg_right card (sq_nonneg (Real.log ((z:ℝ)+1)))
  linarith only [count,bound true,bound false]

#print axioms large_shift_factor_bound
end Arxiv.«2211.10788».RoughReturns
