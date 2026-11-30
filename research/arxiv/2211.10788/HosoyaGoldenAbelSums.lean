import HosoyaGoldenPhaseSums
import Mathlib.Algebra.BigOperators.Module

/-! Log-weighted interval estimates for the first Vaughan sum. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real Finset

theorem abel_prefix (f : ℕ→ℝ) (g : ℕ→ℂ) (N : ℕ) {C : ℝ} (mono : Monotone f)
    (zero : f 0=0) (bd : ∀ e, ‖∑ n∈range e,g n‖≤C) :
    ‖∑ n∈range (N+1),f n • g n‖ ≤ 2*f N*C := by
  have pos (n) : 0≤f n := zero ▸ mono (Nat.zero_le n)
  rw [sum_range_by_parts,Nat.add_sub_cancel]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _)]
  have step (i) : ‖(f (i+1)-f i) • ∑ j∈range (i+1),g j‖ ≤ (f (i+1)-f i)*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (mono (Nat.le_succ i)))]
    exact mul_le_mul_of_nonneg_left (bd _) (sub_nonneg.mpr (mono (Nat.le_succ i)))
  have total := (norm_sum_le ..).trans (sum_le_sum (s:=range N) fun i _ => step i)
  rw [← sum_mul,sum_range_sub,zero,sub_zero] at total
  linarith [mul_le_mul_of_nonneg_left (bd (N+1)) (pos N)]

theorem log_nat_mono : Monotone (fun n : ℕ => Real.log n) := by
  intro m n le
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · rcases Nat.eq_zero_or_pos n with rfl|np
    · rfl
    · change Real.log (0:ℕ)≤Real.log (n:ℝ)
      rw [Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast np)
  · exact Real.log_le_log (by exact_mod_cast mp) (by exact_mod_cast le)

theorem golden_log_prefix {k M h : ℕ} (hk : 0<k) (hm : 0<M) (hh : 0<h) (b : ℤ) (N : ℕ) :
    ‖∑ n∈Icc 1 N,(Real.log n:ℂ)*(phase (angle k b M))^(h*n)‖ ≤
      2*Real.log N*((M:ℝ)*(3*k+M)*h) := by
  let g (n : ℕ) := phase (angle k b M)^(h*n)
  have lim (e) : ‖∑ i∈range e,g i‖≤(M:ℝ)*(3*k+M)*h :=
    by simpa only [g,range_eq_Ico] using golden_interval hk hm hh b 0 e
  have bd := abel_prefix (fun n : ℕ => Real.log n) g N log_nat_mono (by simp) lim
  have eq : (∑ n∈Icc 1 N, (Real.log n:ℂ)*g n)=∑ n∈range (N+1),(Real.log n:ℂ)*g n := by
    apply sum_subset
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    · intro n hn out
      have e : n=0 := by simp only [mem_range] at hn;simp only [mem_Icc,not_and] at out;omega
      simp [e]
  change ‖∑ n∈Icc 1 N,(Real.log n:ℂ)*g n‖≤_
  rw [eq]
  simpa only [Complex.real_smul] using bd

#print axioms golden_log_prefix
end Arxiv.«2211.10788».PrimeRotation
