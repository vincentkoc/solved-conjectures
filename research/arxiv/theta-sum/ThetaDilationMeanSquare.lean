import ThetaReciprocalFibers
import ThetaFourierBound

/-! Mean square of a superposition of nonzero additive dilations of a finite reciprocal set. -/
namespace Arxiv.«2501.03234».ThetaDilationMeanSquare
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def wave (D : Finset (ZMod p)) (x : ZMod p) := ∑ d∈D,ZMod.stdAddChar (d*x)

theorem energy (D : Finset (ZMod p)) {t : ZMod p} (ht : t≠0) :
    ∑ x : ZMod p, ‖wave D (t*x)‖^2=(p:ℝ)*D.card := by
  classical
  rw [show (∑ x : ZMod p,‖wave D (t*x)‖^2)=∑ x : ZMod p,‖wave D x‖^2 from
    Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x => ‖wave D x‖^2)]
  have H := ThetaReciprocalFibers.integer_parseval (q:=p) (fun d => if d∈D then 1 else 0)
  simpa [wave,ite_mul,←sum_filter] using H

def expansion (D : Finset (ZMod p)) (c : ZMod p → ℂ) (x : ZMod p) :=
  ∑ t∈univ.erase 0,c t*wave D (t*x)

theorem expansion_bound (D : Finset (ZMod p)) (c : ZMod p → ℂ) :
    ∑ x : ZMod p,‖expansion D c x‖^2 ≤
      (∑ t∈univ.erase 0,‖c t‖)^2*((p:ℝ)*D.card) := by
  classical
  let T := univ.erase (0:ZMod p)
  let U := ∑ t∈T,‖c t‖
  have hpoint (x : ZMod p) : ‖expansion D c x‖^2 ≤ U*∑ t∈T,‖c t‖*‖wave D (t*x)‖^2 := by
    have hnorm := norm_sum_le T (fun t => c t*wave D (t*x))
    simp only [norm_mul] at hnorm
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun t _ => norm_nonneg (c t)) (fun t _ => mul_nonneg (norm_nonneg (c t)) (sq_nonneg _))
    intro t _
    rw [mul_pow]
    exact le_of_eq (by ring)
  apply (sum_le_sum (fun x _ => hpoint x)).trans_eq
  rw [←mul_sum,sum_comm]
  have hrow (t : ZMod p) (ht : t∈T) : (∑ x : ZMod p,‖c t‖*‖wave D (t*x)‖^2)=‖c t‖*((p:ℝ)*D.card) := by
    rw [←mul_sum,energy D (mem_erase.mp ht).1]
  rw [sum_congr rfl hrow,←sum_mul]
  change U*(U*((p:ℝ)*D.card))=U^2*((p:ℝ)*D.card)
  ring

#print axioms energy
#print axioms expansion_bound
end
end Arxiv.«2501.03234».ThetaDilationMeanSquare
