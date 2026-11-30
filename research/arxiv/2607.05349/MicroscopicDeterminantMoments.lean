import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting
import MicroscopicExponentialMoments

/-! The actual similarity determinant has a nonzero derivative below the factorial
of the number of points. The order is detected by signed moments of permutation lengths. -/

open Finset Equiv Matrix Real

namespace Arxiv.«2607.05349».MomentTest

variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

noncomputable def freq (σ : Equiv.Perm X) : ℝ := -∑ i, dist (σ i) i

omit [DecidableEq X] in
private theorem freq_identity : freq (1 : Equiv.Perm X) = 0 := by simp [freq]

omit [DecidableEq X] in
private theorem freq_separate {σ : Equiv.Perm X} (h : σ ≠ 1) : freq σ ≠ 0 := by
  have move : ∃ i, σ i ≠ i := by
    by_contra! hh
    exact h (Equiv.ext hh)
  obtain ⟨i, hi⟩ := move
  have pos : 0 < ∑ j, dist (σ j) j := lt_of_lt_of_le (dist_pos.mpr hi)
    (single_le_sum (f := fun j => dist (σ j) j) (fun _ _ => dist_nonneg) (mem_univ i))
  exact neg_ne_zero.mpr pos.ne'

def sgn (σ : Equiv.Perm X) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem det_expansion (t : ℝ) :
    (similarityMatrix X t).det = ∑ σ : Equiv.Perm X, sgn σ * exp (freq σ * t) := by
  rw [det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  change (∏ i, exp (-t * dist (σ i) i)) = _
  rw [← Real.exp_sum]
  congr 1
  rw [← mul_sum, freq]
  ring

theorem det_jet (k : ℕ) :
    iteratedDeriv k (fun t => (similarityMatrix X t).det) 0 =
      ∑ σ : Equiv.Perm X, sgn σ * (freq σ)^k := by
  simp_rw [det_expansion]
  rw [iteratedDeriv_fun_sum (f := fun (σ : Equiv.Perm X) t => sgn σ * exp (freq σ * t))
    (fun _ _ => by fun_prop)]
  apply sum_congr rfl
  intro σ _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  simp

theorem nonzero_det_jet :
    ∃ k < (Fintype.card X).factorial, iteratedDeriv k (fun t => (similarityMatrix X t).det) 0 ≠ 0 := by
  classical
  let S := (univ : Finset (Equiv.Perm X)).erase 1
  obtain ⟨k, hk, nz⟩ := detect S 0 1 freq sgn one_ne_zero
    (fun i hi => freq_separate (mem_erase.mp hi).1)
  have hc := card_erase_add_one (s := (univ : Finset (Equiv.Perm X))) (mem_univ 1)
  change S.card + 1 = _ at hc
  rw [card_univ, Fintype.card_perm] at hc
  refine ⟨k, by omega, ?_⟩
  rw [det_jet, ← sum_erase_add _ _ (mem_univ (1 : Equiv.Perm X)), add_comm]
  simpa [moment, S, freq_identity, sgn] using nz

#print axioms Arxiv.«2607.05349».MomentTest.det_expansion
#print axioms Arxiv.«2607.05349».MomentTest.det_jet
#print axioms Arxiv.«2607.05349».MomentTest.nonzero_det_jet

end Arxiv.«2607.05349».MomentTest
