import Green51DerivativeCounts
import Green51Hadamard
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Character sums at the two-preimage derivative threshold -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green51FibreGraphs Green51Hadamard
open scoped Classical
local notation "F" => ZMod 2
variable {W V : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

def mass (f : W→V) (l : Module.Dual F V) : ℤ := ∑ x : W, sign (l (f x))

omit [Module F W] [AddCommGroup W] [DecidableEq W] [Fintype V] [DecidableEq V] in
@[simp] theorem mass_zero (f : W→V) : mass f 0=(Fintype.card W : ℤ) := by simp [mass,sign]

theorem mass_square {f : W→V} (good : coversDerivatives f) (eq : Fintype.card W=2*Fintype.card V)
    {l : Module.Dual F V} (nl : l≠0) : (mass f l)^2=(Fintype.card W : ℤ) := by
  let p := fun x : W => sign (l (f x))
  have row (w : W) : (∑ x : W, p x*p (x+w))=if w=0 then (Fintype.card W : ℤ) else 0 := by
    by_cases nw : w=0
    · subst w
      have self (x : W) : p x*p x=1 := by simp only [p,sign]; split <;> norm_num
      simp [self]
    rw [if_neg nw]
    have sum := weighted_fibres f w (fun v => sign (l v))
    simp only [exact_two good eq nw,two_smul,sum_add_distrib,character_sum,if_neg nl,zero_add] at sum
    simpa only [p,derivative,map_add,sign_add] using sum.symm
  calc
    _ = ∑ x : W, ∑ y : W, p x*p y := by simp only [mass,p,pow_two,sum_mul,mul_sum]; rw [sum_comm]
    _ = ∑ x : W, ∑ w : W, p x*p (x+w) := by
      apply sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => p x*p y)).symm
    _ = _ := by rw [sum_comm]; simp_rw [row]; simp

variable [Fintype (Module.Dual F V)]

omit [DecidableEq V] in
theorem dual_count : Fintype.card (Module.Dual F V)=Fintype.card V := by
  rw [Module.card_eq_pow_finrank (K:=F),Module.card_eq_pow_finrank (K:=F) (V:=V),Subspace.dual_finrank_eq]

theorem eval_sum (v : V) : (∑ l : Module.Dual F V, sign (l v)) =
    if v=0 then (Fintype.card V : ℤ) else 0 := by
  classical
  have eq : Module.Dual.eval F V v=0 ↔ v=0 := (Module.evalEquiv F V).map_eq_zero_iff
  simpa only [Module.Dual.eval_apply,eq,dual_count] using character_sum (Module.Dual.eval F V v)

omit [Module F W] [AddCommGroup W] [DecidableEq W] in
theorem total_mass (f : W→V) : (∑ l : Module.Dual F V, mass f l) =
    (Fintype.card V : ℤ)*(univ.filter (fun x : W => f x=0)).card := by
  simp only [mass]
  rw [sum_comm]
  simp_rw [eval_sum]
  simp [sum_ite,mul_comm]

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.mass
#print axioms Green51ReciprocalLabels.mass_zero
#print axioms Green51ReciprocalLabels.mass_square
#print axioms Green51ReciprocalLabels.dual_count
#print axioms Green51ReciprocalLabels.eval_sum
#print axioms Green51ReciprocalLabels.total_mass
