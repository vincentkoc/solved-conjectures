import HosoyaFrequencyAlgebra
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Newton interpolation for a sequence in a generalized shift eigenspace. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def sequenceShift : Module.End K (ℕ → K) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem newton_polynomial (g : ℕ → K) (k : ℕ) (zero : (fwdDiff 1)^[k] g=0) :
    ∃ p : K[X], ∀ n : ℕ, g n=p.eval (n:K) := by
  let diff (j : ℕ) := (fwdDiff 1)^[j] g 0
  let p : K[X] := ∑ j ∈ range k, C (diff j/(j.factorial:K))*descPochhammer K j
  have vanish {j : ℕ} (hj : k≤j) : diff j=0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [diff,add_comm k i,Function.iterate_add_apply,zero]
    clear hj
    have z : (fwdDiff 1)^[i] (0 : ℕ → K)=0 := by
      induction i with
      | zero => rfl
      | succ i h => rw [Function.iterate_succ_apply',h]; ext n; simp [fwdDiff]
    rw [z]
    rfl
  refine ⟨p,?_⟩
  intro n
  have first : g n=∑ j ∈ range (n+1), (n.choose j : K)*diff j := by
    simpa only [zero_add,nsmul_one,nsmul_eq_mul,Nat.cast_id,mul_one,diff] using shift_eq_sum_fwdDiff_iter 1 g n 0
  rw [first]
  calc
    _ = ∑ j ∈ range k, (n.choose j : K)*diff j := by
      rcases le_total (n+1) k with h|h
      · apply sum_subset (range_mono h)
        intro j _ hj
        have e : n+1≤j := not_lt.mp (fun v => hj (mem_range.mpr v))
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le e)]
      · symm
        apply sum_subset (range_mono h)
        intro j _ hj
        simp [vanish (not_lt.mp (fun e => hj (mem_range.mpr e)))]
    _ = _ := by
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
      apply sum_congr rfl
      intro j _
      have nz : (j.factorial:K)≠0 := by exact_mod_cast j.factorial_ne_zero
      field_simp

omit [CharZero K] in
private theorem twisted_shift (a : K) (g : ℕ → K) (k n : ℕ) :
    (((sequenceShift - a • 1)^k : Module.End K (ℕ → K)) (fun j : ℕ => a^j*g j)) n =
      a^(n+k)*(fwdDiff 1)^[k] g n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    let v := ((sequenceShift - a • 1)^k : Module.End K (ℕ → K)) (fun j : ℕ => a^j*g j)
    change v (n+1)-a*v n=_
    dsimp only [v]
    rw [ih,ih,Function.iterate_succ_apply']
    simp only [fwdDiff]
    rw [show n+1+k=n+k+1 by omega,pow_succ,show n+(k+1)=n+k+1 by omega,pow_succ]
    ring

theorem generalized_frequency {a : K} (ha : a≠0) {f : ℕ→K} {k : ℕ}
    (zero : ((sequenceShift - a • 1)^k : Module.End K (ℕ→K)) f=0) :
    ∃ p : K[X], ∀ n : ℕ, f n=a^n*p.eval (n:K) := by
  let g (n : ℕ) := f n / a^n
  have prod : (fun n : ℕ => a^n*g n)=f := by ext n; dsimp [g]; field_simp
  have nil : (fwdDiff 1)^[k] g=0 := by
    funext n
    have h := twisted_shift a g k n
    rw [prod,zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ha)
  obtain ⟨p,h⟩ := newton_polynomial g k nil
  exact ⟨p,fun n => ((congrFun prod n).symm.trans (congrArg (a^n*·) (h n)))⟩

#print axioms generalized_frequency
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
