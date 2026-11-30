import Green39BinomialAvoidance

/-! # Exponential bounds for the probability of prescribed empty spacings -/

open Real

namespace Green39SpacingAvoidanceSandwich

private theorem factor {x v b : ℝ} (bp : 0 < b) (small : b ≤ x) (vn : 0 ≤ v) :
    (x+v)*exp (-(v/b)) ≤ x := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have ratio : 0 ≤ v/b := div_nonneg vn bp.le
  have step := mul_le_mul_of_nonneg_right small ratio
  have inv : b*(v/b)=v := by field_simp
  calc
    x+v ≤ x*(v/b+1) := by nlinarith only [step,inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (bp.le.trans small)

theorem lower (N v b k : ℕ) (bp : 0 < b) (room : b+v+k ≤ N) :
    (N.choose k : ℝ)*(exp (-((v:ℝ)/b)))^k ≤ ((N-v).choose k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have fit : b+v+k ≤ N := by omega
    have lower_k := ih fit
    let E := exp (-((v:ℝ)/b))
    have step := factor (x:=((N-v-k : ℕ):ℝ)) (v:=(v:ℝ)) (by exact_mod_cast bp : 0 < (b:ℝ))
      (by exact_mod_cast (show b ≤ N-v-k by omega)) (Nat.cast_nonneg _)
    have eq : ((N-v-k : ℕ):ℝ)+v=((N-k : ℕ):ℝ) := by
      exact_mod_cast (show N-v-k+v=N-k by omega)
    rw [eq] at step
    change ((N-k : ℕ):ℝ)*E ≤ ((N-v-k : ℕ):ℝ) at step
    change (N.choose (k+1):ℝ)*E^(k+1) ≤ ((N-v).choose (k+1):ℝ)
    have a : (N.choose (k+1):ℝ)*(k+1)=(N.choose k:ℝ)*((N-k : ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have a' : ((N-v).choose (k+1):ℝ)*(k+1)=((N-v).choose k:ℝ)*((N-v-k : ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (N-v) k
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<k+1 by positivity)).mp
    calc
      _ = ((N.choose (k+1):ℝ)*(k+1))*E^(k+1) := by ring
      _ = ((N.choose k:ℝ)*E^k)*(((N-k : ℕ):ℝ)*E) := by rw [a, pow_succ]; ring
      _ ≤ ((N-v).choose k:ℝ)*((N-v-k : ℕ):ℝ) := by
        exact mul_le_mul lower_k step (by dsimp [E]; positivity) (Nat.cast_nonneg _)
      _ = _ := a'.symm

/-- The lower and upper exponents differ only by the sampling and deletion budgets. -/
theorem sandwich {N v k : ℕ} (room : v+k < N) :
    exp (-((v:ℝ)*k/(N-v-k : ℕ))) ≤ ((N-v).choose k:ℝ)/(N.choose k:ℝ) ∧
      ((N-v).choose k:ℝ)/(N.choose k:ℝ) ≤ exp (-((v:ℝ)*k/N)) := by
  have den : 0 < (N.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
  constructor
  · apply (le_div_iff₀ den).mpr
    have lo := lower N v (N-v-k) k (by omega) (by omega)
    rw [← exp_nat_mul] at lo
    rw [mul_comm]
    have e : (k:ℝ)*(-((v:ℝ)/(N-v-k : ℕ))) = -((v:ℝ)*k/(N-v-k : ℕ)) := by ring
    rwa [e] at lo
  · have hi := Green39BinomialAvoidance.avoid_exp (p:=N) (m:=N-v) (k:=k) (by omega) (by omega)
      (Nat.sub_le _ _)
    rw [Nat.cast_sub (by omega : v ≤ N)] at hi
    simpa only [sub_sub_cancel, neg_mul, neg_div] using hi

/-- The relative spacing error is uniform over all placements of the prescribed lengths. -/
theorem log_error {N v k : ℕ} (room : v+k < N) :
    |log (((N-v).choose k:ℝ)/(N.choose k:ℝ)) + (v:ℝ)*k/N| ≤
      (v:ℝ)*k*(v+k)/((N:ℝ)*((N-v-k:ℕ):ℝ)) := by
  obtain ⟨lo,hi⟩ := sandwich room
  have hp : 0 < ((N-v).choose k:ℝ)/(N.choose k:ℝ) := (exp_pos _).trans_le lo
  have low := log_le_log (exp_pos _) lo
  have upp := log_le_log hp hi
  rw [log_exp] at low upp
  rw [abs_of_nonpos (by linarith only [upp])]
  have Npos : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have Bpos : (0:ℝ)<(N-v-k : ℕ) := by exact_mod_cast (show 0 < N-v-k by omega)
  have identity : (v:ℝ)*k/((N-v-k:ℕ):ℝ)-(v:ℝ)*k/N =
      (v:ℝ)*k*(v+k)/((N:ℝ)*((N-v-k:ℕ):ℝ)) := by
    field_simp
    push_cast [Nat.cast_sub (by omega : v ≤ N),Nat.cast_sub (by omega : k ≤ N-v)]
    ring
  rw [← identity]
  linarith only [low]

#print axioms log_error
#print axioms lower
#print axioms sandwich

end Green39SpacingAvoidanceSandwich
