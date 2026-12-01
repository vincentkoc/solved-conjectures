import RunnerDyadicCells

/-! The frequency of exact antipodes, with an explicit boundary error in every finite box. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

theorem power_step {x y M : ℝ} (k : ℕ) (hy : 0≤y) (hxy : y≤x) (hx : x≤M)
    (hstep : x-y≤1) : |x^k-y^k| ≤ k*M^(k-1) := by
  have hx₀ := hy.trans hxy
  have h := abs_pow_sub_pow_le x y k
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg (hy.trans hxy),abs_of_nonneg hy,
    max_eq_left hxy] at h
  calc
    _ ≤ _ := h
    _ ≤ 1*(k:ℝ)*M^(k-1) := by gcongr
    _ = _ := by ring

theorem local_discrepancy {r s : ℝ} (k : ℕ) (hr : 0≤r) (hrs : r≤ s) (hstep : s-r≤1) :
    |((2:ℝ)^k-1)*s^k+r^k-(r+s)^k| ≤ (2:ℝ)^k*k*(r+s)^(k-1) := by
  have hpos : 0 ≤ (2:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h₁ := power_step (M:=r+s) k hr hrs (by linarith) hstep
  have h₂ := power_step (x:=r+s) (y:=2*r) (M:=r+s) k (by positivity) (by linarith)
    (by rfl) (by linarith)
  have eq : ((2:ℝ)^k-1)*s^k+r^k-(r+s)^k =
      ((2:ℝ)^k-1)*(s^k-r^k)-((r+s)^k-(2*r)^k) := by rw [mul_pow]; ring
  rw [eq]
  calc
    _ ≤ |((2:ℝ)^k-1)*(s^k-r^k)|+|(r+s)^k-(2*r)^k| := abs_sub _ _
    _ = ((2:ℝ)^k-1)*|s^k-r^k|+|(r+s)^k-(2*r)^k| := by rw [abs_mul,abs_of_nonneg hpos]
    _ ≤ ((2:ℝ)^k-1)*((k:ℝ)*(r+s)^(k-1))+((k:ℝ)*(r+s)^(k-1)) := by gcongr
    _ = _ := by ring

theorem half_power_budget (k : ℕ) (hk : 2≤k) (N : ℕ) :
    (2:ℝ)*((N/2:ℕ):ℝ)^(k-1) ≤ (N:ℝ)^(k-1) := by
  have hN : 2*((N/2:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast (show 2*(N/2)≤N by omega)
  have ht : (2:ℝ) ≤ 2^(k-1) := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(k-1)*((N/2:ℕ):ℝ)^(k-1) := by gcongr
    _ = _ := (mul_pow ..).symm
    _ ≤ _ := by gcongr

theorem hit_card_error {k : ℕ} (hk : 2≤k) (N : ℕ) :
    |((2:ℝ)^k-1)*(hits k N).card-(N:ℝ)^k| ≤ 2*(2:ℝ)^k*k*(N:ℝ)^(k-1) := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N=0
    · subst N
      have he : hits k 0=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v h
        have hv := ((mem_hits (by omega) _).mp h).1 (⟨0,by omega⟩ : Fin k)
        omega
      simp [he,show k≠0 by omega,show k-1≠0 by omega]
    have hr : N/2<N := by omega
    have old := ih (N/2) hr
    let r : ℝ := (N/2:ℕ)
    let s : ℝ := ((N+1)/2:ℕ)
    have hn : r+s=(N:ℝ) := by dsimp [r,s]; exact_mod_cast (show N/2+(N+1)/2=N by omega)
    have hl : r≤ s := by dsimp [r,s]; exact_mod_cast (show N/2≤(N+1)/2 by omega)
    have hu : s-r≤1 := by
      have hh : s≤r+1 := by dsimp [r,s]; exact_mod_cast (show (N+1)/2≤N/2+1 by omega)
      linarith
    have step := local_discrepancy k (r:=r) (s:=s) (by dsimp [r]; positivity) hl hu
    rw [hn] at step
    have scale := half_power_budget k hk N
    change 2*r^(k-1)≤(N:ℝ)^(k-1) at scale
    have scale' := mul_le_mul_of_nonneg_left scale (show 0≤(2:ℝ)^k*k by positivity)
    rw [hit_card_rec (by omega : 0<k)]
    push_cast
    change |(2^k-1)*(s^k+((hits k (N/2)).card:ℝ))-(N:ℝ)^k| ≤ _
    have eq : ((2:ℝ)^k-1)*(s^k+((hits k (N/2)).card:ℝ))-(N:ℝ)^k =
        (((2:ℝ)^k-1)*(hits k (N/2)).card-r^k)+(((2:ℝ)^k-1)*s^k+r^k-(N:ℝ)^k) := by ring
    rw [eq]
    change |(2^k-1)*((hits k (N/2)).card:ℝ)-r^k| ≤ 2*2^k*k*r^(k-1) at old
    exact (abs_add_le ..).trans ((add_le_add old step).trans (by linarith))

#print axioms LonelyRunnerConjecture.HalfScale.hit_card_error

end LonelyRunnerConjecture.HalfScale
