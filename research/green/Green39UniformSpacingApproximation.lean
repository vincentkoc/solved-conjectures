import Green39SpacingAvoidanceSandwich
import Green39SpacingBoxes

/-! # Uniform absolute error for multiple prescribed cyclic spacings -/

open Real Green39SpacingAvoidanceSandwich Green39SpacingBoxes Green39HoleGapMarginal

namespace Green39UniformSpacingApproximation

noncomputable def penalty (N K v : ℕ) : ℝ :=
  (v:ℝ)*K*(v+K)/((N:ℝ)*(N-v-K:ℕ))

private theorem penalty_mono {N K v b : ℕ} (le : v ≤ b) (room : b+K < N) :
    penalty N K v ≤ penalty N K b := by
  unfold penalty
  apply div_le_div₀
  · positivity
  · gcongr
  · positivity [show 0 < N-v-K by omega, show 0 < N-b-K by omega, show 0 < N by omega]
  · gcongr

theorem absolute {N K a v b : ℕ} (lo : a ≤ v) (hi : v ≤ b) (room : b+K < N) :
    |((N-v).choose K:ℝ)/(N.choose K:ℝ)-exp (-((v:ℝ)*K/N))| ≤
      exp (-((a:ℝ)*K/N))*penalty N K b := by
  let F := ((N-v).choose K:ℝ)/(N.choose K:ℝ)
  let D := (v:ℝ)*K/N
  let E := penalty N K b
  have fit : v+K < N := by omega
  have ub : F ≤ exp (-D) := (sandwich fit).2
  have pos : 0 < F := (exp_pos _).trans_le (sandwich fit).1
  have logF : -(penalty N K v) ≤ log F + D := (abs_le.mp (log_error fit)).1
  have cmp := penalty_mono (K:=K) hi room
  have below : exp (-D)*exp (-E) ≤ F := by
    rw [← exp_add, ← exp_log pos]
    apply exp_le_exp.mpr
    dsimp [E]
    linarith
  change |F-exp (-D)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr ub)]
  have en : 0 ≤ E := by dsimp [E,penalty]; positivity
  calc
    _ ≤ exp (-D) - exp (-D)*exp (-E) := by linarith only [below]
    _ ≤ exp (-D)*E := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-E)) (exp_pos (-D)).le
      linarith only [h]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ en
      apply exp_le_exp.mpr
      dsimp [D]
      gcongr

theorem for_tail {k n a v b : ℕ} (pos : 0 < k) (av : a ≤ v) (vb : v ≤ b) (room : b < n) :
    |(tail k n v:ℝ)/(tail k n 0:ℝ) - exp (-((v:ℝ)*(k-1:ℕ)/(k+n-1:ℕ)))| ≤
      exp (-((a:ℝ)*(k-1:ℕ)/(k+n-1:ℕ)))*penalty (k+n-1) (k-1) b := by
  rw [tail_ratio pos (by omega)]
  exact absolute av vb (by omega)

#print axioms absolute
#print axioms for_tail

end Green39UniformSpacingApproximation
