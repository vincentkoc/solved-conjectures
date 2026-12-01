import Erdos66PolynomialSpectralTests
import Erdos66GaussianCutoffSandwich

/-! Comparison of hard-cutoff sums with the polynomial tests. The same
radial difference controls the absolute error of every unit twist. -/

open Real Complex Filter Finset Polynomial Erdos66AbelSquareIdentity
  Erdos66ExponentialTests Erdos66GaussianMomentFunctional Erdos66PolynomialSpectralTests
  Erdos66RadialMoments
open scoped Topology

namespace Erdos66IntervalMomentInversion

noncomputable def hard (A : Set ℕ) (N : ℕ) (w : ℂ) := ∑ n∈range (N+1), term A w n
noncomputable def cut (A : Set ℕ) (N : ℕ) (w : ℂ) (n : ℕ) :=
  term A w n * (step (node 1) (coord N n):ℂ)

theorem step_coord {N : ℕ} (np : 0 < N) (n : ℕ) :
    step (node 1) (coord N n) = if n ≤ N then 1 else 0 := by
  have nr : (0:ℝ)<N := by exact_mod_cast np
  unfold step node coord radius
  simp only [←Real.exp_nat_mul, Real.exp_le_exp]
  have h : -((1:ℝ)^2) ≤ n*(-1/N) ↔ n ≤ N := by
    rw [show (n:ℝ)*(-1/N)= -n/N by ring,le_div_iff₀ nr]
    norm_num
  simp only [h]

theorem hasSum_cut (A : Set ℕ) {N : ℕ} (np : 0 < N) (w : ℂ) :
    HasSum (cut A N w) (hard A N w) := by
  have eqn (n : ℕ) : cut A N w n = if n ≤ N then term A w n else 0 := by
    rw [cut,step_coord np]
    split_ifs <;> simp
  have h : HasSum (cut A N w) (∑ n∈range (N+1),cut A N w n) := hasSum_sum_of_ne_finset_zero (s:=range (N+1)) (f:=cut A N w)
    (fun n hn => by rw [eqn,if_neg (fun h => hn (mem_range.mpr (by omega)))])
  convert h using 1
  apply sum_congr rfl
  intro n hn
  rw [eqn,if_pos (by have := mem_range.mp hn;omega)]

theorem pointwise (A : Set ℕ) (n : ℕ) {w : ℂ} (unit : ‖w‖=1)
    {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    ((term A 1 n)*(a:ℂ)).re ≤ ((term A 1 n)*(b:ℂ)).re ∧
    ((term A 1 n)*(b:ℂ)).re ≤ ((term A 1 n)*(c:ℂ)).re ∧
    ‖term A w n*(b:ℂ)-term A w n*(a:ℂ)‖ ≤
      ((term A 1 n)*(c:ℂ)).re-((term A 1 n)*(a:ℂ)).re := by
  classical
  by_cases mem : n∈A
  · simp only [term,if_pos mem,one_pow,one_mul,Complex.ofReal_re,←mul_sub,←Complex.ofReal_sub,
      norm_mul,norm_pow,unit,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)]
    exact ⟨ab,bc,sub_le_sub_right bc a⟩
  · simp [term,mem]

theorem compare (A : Set ℕ) {N : ℕ} (np : 0<N) (l h : ℝ[X])
    (bracket : ∀ u ∈ Set.Icc (0:ℝ) 1,
      u*l.eval u ≤ step (node 1) u ∧ step (node 1) u ≤ u*h.eval u)
    {w : ℂ} (unit : ‖w‖=1) :
    (probe A N 1 l).re ≤ (hard A N 1).re ∧ (hard A N 1).re ≤ (probe A N 1 h).re ∧
    ‖hard A N w-probe A N w l‖ ≤ (probe A N 1 h).re - (probe A N 1 l).re := by
  have inside (n : ℕ) : coord N n ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨rp,lt,_,_⟩ := radius_bounds (by norm_num : (0:ℝ)<1) np
    exact ⟨pow_nonneg rp.le _,pow_le_one₀ rp.le lt.le⟩
  have each (n : ℕ) := pointwise A n unit (bracket _ (inside n)).1 (bracket _ (inside n)).2
  have lo := Complex.hasSum_re (hasSum_weight A np (norm_one (α:=ℂ)) l)
  have hi := Complex.hasSum_re (hasSum_weight A np (norm_one (α:=ℂ)) h)
  have mid := Complex.hasSum_re (hasSum_cut A np 1)
  have diff := (hasSum_cut A np w).sub (hasSum_weight A np unit l)
  have absum := (hi.sub lo).summable.of_nonneg_of_le
    (fun n => norm_nonneg (cut A N w n-weight A N w l n)) (fun n => (each n).2.2)
  refine ⟨hasSum_le (fun n => (each n).1) lo mid,hasSum_le (fun n => (each n).2.1) mid hi,?_⟩
  rw [←diff.tsum_eq]
  exact (norm_tsum_le_tsum_norm absum).trans (hasSum_le (fun n => (each n).2.2) absum.hasSum (hi.sub lo))

end Erdos66IntervalMomentInversion
