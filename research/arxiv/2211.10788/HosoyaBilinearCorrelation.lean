import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A finite bilinear estimate from diagonal and off-diagonal correlations. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset
open scoped ComplexConjugate

theorem row_energy {ι κ : Type*} (S : Finset ι) (T : Finset κ) (v : ι→κ→ℂ) :
    ∑ m∈S, ‖∑ n∈T,v m n‖^2 ≤ ∑ n∈T,∑ k∈T, ‖∑ m∈S,v m n*conj (v m k)‖ := by
  have row (m) : ((‖∑ n∈T,v m n‖^2:ℝ):ℂ)=∑ n∈T,∑ k∈T,v m n*conj (v m k) := by
    rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul]
    simp_rw [mul_sum]
  have eq : ((∑ m∈S,‖∑ n∈T,v m n‖^2:ℝ):ℂ)=∑ n∈T,∑ k∈T,∑ m∈S,v m n*conj (v m k) := by
    rw [Complex.ofReal_sum]
    simp_rw [row]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [sum_comm]
  calc ∑ m∈S, ‖∑ n∈T,v m n‖^2 = ‖((∑ m∈S,‖∑ n∈T,v m n‖^2:ℝ):ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
       _ ≤ _ := by
        rw [eq]
        exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)

theorem bilinear_block {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (a : ι→ℂ) (v : ι→κ→ℂ) {A R K : ℝ} (hK : 0≤K)
    (ha : ∀ m∈S, ‖a m‖≤A)
    (diagonal : ∀ n∈T, ‖∑ m∈S,v m n*conj (v m n)‖≤R)
    (mixed : ∀ n∈T, ∀ k∈T, n≠k → ‖∑ m∈S,v m n*conj (v m k)‖≤K) :
    ‖∑ m∈S,a m*∑ n∈T,v m n‖^2 ≤ (S.card*A^2)*(T.card*(R+T.card*K)) := by
  classical
  have each {n} (hn : n∈T) : (∑ k∈T, ‖∑ m∈S,v m n*conj (v m k)‖)≤R+T.card*K := by
    calc _ ≤ ∑ k∈T, ((if n=k then R else 0)+K) := by
               apply sum_le_sum
               intro k hk
               by_cases eq : n=k
               · subst k
                 simp only [if_true]
                 linarith [diagonal n hn]
               · simpa [eq] using mixed n hn k hk eq
         _ = _ := by simp [sum_add_distrib,hn,nsmul_eq_mul]
  have energy := (row_energy S T v).trans (sum_le_sum fun _ h => each h)
  simp only [sum_const,nsmul_eq_mul] at energy
  have mass : (∑ m∈S,‖a m‖^2)≤S.card*A^2 := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum fun m h => pow_le_pow_left₀ (norm_nonneg (a m)) (ha m h) 2)
  have tri := norm_sum_le S (fun m => a m*∑ n∈T,v m n)
  simp only [norm_mul] at tri
  apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
  apply (sum_mul_sq_le_sq_mul_sq S (fun m => ‖a m‖) (fun m => ‖∑ n∈T,v m n‖)).trans
  exact mul_le_mul mass energy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

#print axioms row_energy
#print axioms bilinear_block
end Arxiv.«2211.10788».PrimeRotation
