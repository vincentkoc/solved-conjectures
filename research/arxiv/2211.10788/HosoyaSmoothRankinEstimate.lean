import HosoyaSmoothHarmonicBound

/-! Rankin's estimate for a finite set of smooth integers, with an explicit comparison of Euler products. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real IndexDivisors
noncomputable section

private theorem factor_bound {u w : ℝ} (up : 0 ≤ u) (us : u < 1)
    (small : w ≤ 3/4) (ratio : w ≤ 2*u) :
    (1-w)⁻¹ ≤ ((1-u)⁻¹)^8 := by
  have wu : (1-w)⁻¹ ≤ 1+8*u := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-w)]
    nlinarith only [ratio,mul_nonneg up (show 0 ≤ 3-4*w by linarith)]
  have base : 1+u ≤ (1-u)⁻¹ := by
    rw [←one_div, le_div_iff₀ (by linarith : 0 < 1-u)]
    nlinarith only [sq_nonneg u]
  have bern := one_add_mul_le_pow (show -2 ≤ u by linarith) 8
  exact wu.trans ((by simpa [mul_comm] using bern : 1+8*u ≤ (1+u)^8).trans
    (pow_le_pow_left₀ (by linarith) base 8))

private theorem rankin_sum (Y : ℕ) {s : ℝ} (pos : 0 < s) (S : Finset ℕ)
    (smooth : ∀ n∈S,n∈(Y+1).smoothNumbers) :
    ∑ n∈S,(n:ℝ)^(-s) ≤ ∏ q∈Y.primesLE,(1-(q:ℝ)^(-s))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)^(-s)
      map_one' := by simp
      map_mul' := by intro a b;push_cast;exact mul_rpow (by positivity) (by positivity) }
  have small {q : ℕ} (hq : q.Prime) : ‖f q‖ < 1 := by
    change ‖(q:ℝ)^(-s)‖<1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by linarith)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric small (Y+1)).2
  have h : HasSum ((Y+1).smoothNumbers.indicator (fun n : ℕ => (n:ℝ)^(-s)))
      (∏ q∈Y.primesLE,(1-(q:ℝ)^(-s))⁻¹) := hasSum_subtype_iff_indicator.mp hs
  have eq : (∑ n∈S,(n:ℝ)^(-s)) = ∑ n∈S,(Y+1).smoothNumbers.indicator (fun j : ℕ => (j:ℝ)^(-s)) n :=
    sum_congr rfl fun n hn => (Set.indicator_of_mem (smooth n hn) (fun j : ℕ => (j:ℝ)^(-s))).symm
  rw [eq]
  exact sum_le_hasSum S (fun n _ => Set.indicator_nonneg (fun j _ => by positivity) n) h

theorem rankin_card_bound {X Y : ℕ} {s : ℝ} (pos : 0<s) (S : Finset ℕ)
    (smooth : ∀ n∈S,n∈(Y+1).smoothNumbers) (size : ∀ n∈S,n ≤ X)
    (shift : ∀ q∈Y.primesLE, (q:ℝ)^(-s) ≤ 3/4 ∧ (q:ℝ)^(-s) ≤ 2/(q:ℝ)) :
    (S.card:ℝ) ≤ (X:ℝ)^s*(smoothEuler Y)^8 := by
  have one {n : ℕ} (hn : n∈S) : 1 ≤ (X:ℝ)^s*(n:ℝ)^(-s) := by
    have nonzero := Nat.ne_zero_of_mem_smoothNumbers (smooth n hn)
    have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nonzero
    rw [Real.rpow_neg np.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos np _),one_mul]
    exact Real.rpow_le_rpow np.le (by exact_mod_cast size n hn) pos.le
  have ranks := rankin_sum Y pos S smooth
  have factor {q : ℕ} (hq : q∈Y.primesLE) : (1-(q:ℝ)^(-s))⁻¹ ≤ ((1-1/(q:ℝ))⁻¹)^8 := by
    have qp := Nat.prime_of_mem_primesLE hq
    apply factor_bound (by positivity) ((div_lt_one (by exact_mod_cast qp.pos)).mpr (by exact_mod_cast qp.one_lt))
      (shift q hq).1
    simpa only [div_eq_mul_inv,one_mul] using (shift q hq).2
  have pr : (∏ q∈Y.primesLE,(1-(q:ℝ)^(-s))⁻¹) ≤ (smoothEuler Y)^8 := by
    rw [smoothEuler,←prod_pow]
    apply prod_le_prod _ (fun q hq => factor hq)
    intro q hq
    exact inv_nonneg.mpr (by linarith [(shift q hq).1])
  calc
    (S.card:ℝ) = ∑ _n∈S,(1:ℝ) := by simp
    _ ≤ ∑ n∈S,(X:ℝ)^s*(n:ℝ)^(-s) := sum_le_sum (fun n hn => one hn)
    _ ≤ (X:ℝ)^s*(smoothEuler Y)^8 := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (ranks.trans pr) (by positivity)

#print axioms rankin_card_bound
end
end Arxiv.«2211.10788».SelfDivisorCounts
