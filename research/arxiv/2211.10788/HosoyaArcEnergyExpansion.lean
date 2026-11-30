import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The second moment of a finite trigonometric polynomial at a weighted finite sample. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Complex
open scoped ComplexConjugate
noncomputable section

def arcEval (I : Finset ℕ) (c : ℕ→ℝ) (z : ℂ) := ∑ i∈I,(c i:ℂ)*z^i

def arcGram (S : Finset ℕ) (w : ℕ→ℝ) (z : ℕ→ℂ) (i j : ℕ) : ℂ :=
  ∑ n∈S,(w n:ℂ)*(z n^i*conj (z n^j))

theorem expand_arc_energy (S I : Finset ℕ) (w c : ℕ→ℝ) (z : ℕ→ℂ) :
    ((∑ n∈S,w n*‖arcEval I c (z n)‖^2:ℝ):ℂ) =
    ∑ i∈I,∑ j∈I,(c i:ℂ)*(c j:ℂ)*arcGram S w z i j := by
  have one (v : ℂ) : ((‖arcEval I c v‖^2:ℝ):ℂ)=
      ∑ i∈I,∑ j∈I,(c i:ℂ)*(c j:ℂ)*(v^i*conj (v^j)) := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    unfold arcEval
    rw [map_sum,Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [map_mul,Complex.conj_ofReal]
    ring
  push_cast
  simp_rw [←Complex.ofReal_pow,one,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold arcGram
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem arc_energy_error {S I : Finset ℕ} {w c : ℕ→ℝ} {z : ℕ→ℂ} {mass ε : ℝ}
    (modes : ∀ i∈I,∀ j∈I,‖arcGram S w z i j-(if i=j then (mass:ℂ) else 0)‖≤ε) :
    |(∑ n∈S,w n*‖arcEval I c (z n)‖^2)-mass*(∑ i∈I,(c i)^2)|≤ε*(∑ i∈I,|c i|)^2 := by
  have diag : ∑ i∈I,∑ j∈I,(c i:ℂ)*(c j:ℂ)*(if i=j then (mass:ℂ) else 0)=
      ((mass*(∑ i∈I,(c i)^2):ℝ):ℂ) := by
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [mul_ite,hi,sq,mul_comm]
  have cs (i j : ℕ) : ‖(c i:ℂ)*(c j:ℂ)*(arcGram S w z i j-(if i=j then (mass:ℂ) else 0))‖ =
      |c i| * |c j| * ‖arcGram S w z i j-(if i=j then (mass:ℂ) else 0)‖ := by
    simp [Real.norm_eq_abs]
  have sum_bound := norm_sum_le I (fun i => ∑ j∈I,(c i:ℂ)*(c j:ℂ)*
    (arcGram S w z i j-(if i=j then (mass:ℂ) else 0)))
  have linear :
      ‖∑ i∈I,∑ j∈I,(c i:ℂ)*(c j:ℂ)*(arcGram S w z i j-(if i=j then (mass:ℂ) else 0))‖ ≤
      ∑ i∈I,∑ j∈I,|c i| * |c j| * ε := by
    apply sum_bound.trans (sum_le_sum ?_)
    intro i hi
    apply (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [cs]
    exact mul_le_mul_of_nonneg_left (modes i hi j hj) (by positivity)
  simp_rw [mul_sub,Finset.sum_sub_distrib] at linear
  rw [←expand_arc_energy,diag,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at linear
  apply linear.trans_eq
  simp_rw [←sum_mul]
  rw [←Finset.sum_mul_sum,sq,mul_comm]

#print axioms expand_arc_energy
#print axioms arc_energy_error
end
end Arxiv.«2211.10788».PrimeRotation
