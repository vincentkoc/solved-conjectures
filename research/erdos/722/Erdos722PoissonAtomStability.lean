import Erdos722PoissonMassNormalization

/-! An explicit probability-mass estimate from the error in the Poisson recurrence. -/
namespace Erdos722.PoissonOverlap
open Finset Filter Topology ProbabilityTheory
noncomputable section

def residual (μ : ℝ) (q : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*q (n+1)-μ*q n

theorem stability_from_residual {q p : ℕ → ℝ} {μ : ℝ} (nonneg : 0≤μ) (small : μ<1)
    (hq : HasSum q 1) (hp : HasSum p 1) (qn : ∀ n,0≤q n) (pn : ∀ n,0≤p n)
    (initial : 0<p 0) (law : ∀ n : ℕ,((n:ℝ)+1)*p (n+1)=μ*p n)
    (finite : Summable (fun n => |residual μ q n|)) :
    (∑' n, |q n-p n|) ≤ 2*((∑' n, |residual μ q n|)/(1-μ)) := by
  let c := q 0 / p 0
  let a (n : ℕ) := q n-c*p n
  have first : a 0=0 := by simp [a,c,div_mul_cancel₀ _ initial.ne']
  have ha : Summable (fun n => |a n|) := by
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hq.summable.add (hp.summable.mul_left |c|))
    intro n
    simpa only [a,abs_mul,abs_of_nonneg (qn n),abs_of_nonneg (pn n)] using abs_sub (q n) (c*p n)
  have step (n : ℕ) : |a (n+1)|≤μ*|a n|+|residual μ q n| := by
    have eq : ((n:ℝ)+1)*a (n+1)=μ*a n+residual μ q n := by
      dsimp [a,residual]
      linear_combination -c * law n
    calc
      _ ≤ ((n:ℝ)+1)*|a (n+1)| := by
        have h : (1:ℝ)≤(n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (a (n+1)))
      _ = |μ*a n+residual μ q n| := by rw [←eq,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
      _ ≤ _ := by simpa only [abs_mul,abs_of_nonneg nonneg] using abs_add_le (μ*a n) (residual μ q n)
  exact (normalize_error hq hp qn pn c).trans (mul_le_mul_of_nonneg_left
    (recurrence_error small first ha finite step) (by norm_num))

def poissonAtom (μ : ℝ) (n : ℕ) := Real.exp (-μ)*μ^n/n.factorial

theorem poisson_l1_bound {q : ℕ → ℝ} {μ : ℝ} (nonneg : 0≤μ) (small : μ<1)
    (hq : HasSum q 1) (qn : ∀ n,0≤q n) (finite : Summable (fun n => |residual μ q n|)) :
    (∑' n,|q n-poissonAtom μ n|) ≤ 2*((∑' n,|residual μ q n|)/(1-μ)) := by
  apply stability_from_residual (p:=poissonAtom μ) nonneg small hq (hasSum_one_poissonMeasure ⟨μ,nonneg⟩) qn _ _ _ finite
  · intro n
    dsimp [poissonAtom]
    positivity
  · simp [poissonAtom,Real.exp_pos]
  · intro n
    dsimp [poissonAtom]
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
    have fac : (n.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have nz : (n:ℝ)+1≠0 := by positivity
    field_simp

#print axioms residual
#print axioms stability_from_residual
#print axioms poissonAtom
#print axioms poisson_l1_bound
end
end Erdos722.PoissonOverlap
