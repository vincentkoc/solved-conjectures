import Green51CompleteAxisSeeds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The two preimages forced by a surjective binary derivative -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green51FibreGraphs
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def derivative (f : W→V) (w x : W) : V := f x+f (x+w)

def coversDerivatives (f : W→V) : Prop := ∀ w : W, w≠0 → Function.Surjective (derivative f w)

def fibres (f : W→V) (w : W) (v : V) : Finset W := univ.filter (fun x => derivative f w x=v)

omit [Module (ZMod 2) V] [Module (ZMod 2) W] [DecidableEq W] in
theorem weighted_fibres {R : Type*} [AddCommMonoid R] (f : W→V) (w : W) (g : V→R) :
    ∑ v : V, (fibres f w v).card • g v = ∑ x : W, g (derivative f w x) := by
  rw [←sum_fiberwise univ (derivative f w) (fun x => g (derivative f w x))]
  apply sum_congr rfl
  intro v _
  rw [←sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

omit [Module (ZMod 2) V] [Module (ZMod 2) W] [DecidableEq W] in
theorem fibre_total (f : W→V) (w : W) :
    ∑ v : V, (fibres f w v).card=Fintype.card W := by
  simpa using weighted_fibres (R:=ℕ) f w (fun _ => 1)

omit [Module (ZMod 2) V] [Fintype V] in
theorem fibre_lower {f : W→V} (good : coversDerivatives f) {w : W} (nw : w≠0) (v : V) :
    2≤(fibres f w v).card := by
  obtain ⟨x,hx⟩ := good w nw v
  have ne : x≠x+w := fun e => nw (add_left_cancel ((add_zero x).trans e)).symm
  refine one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,x+w,mem_filter.mpr ⟨mem_univ _,?_⟩,ne⟩
  simpa only [derivative,add_assoc,ZModModule.add_self,add_zero,add_comm (f (x+w)) (f x)] using hx

theorem domain_lower {f : W→V} (good : coversDerivatives f) {w : W} (nw : w≠0) :
    2*Fintype.card V≤Fintype.card W := by
  calc
    2*Fintype.card V = ∑ _ : V, 2 := by simp [mul_comm]
    _ ≤ _ := (sum_le_sum (fun v _ => fibre_lower good nw v)).trans_eq (fibre_total f w)

theorem exact_two {f : W→V} (good : coversDerivatives f) (eq : Fintype.card W=2*Fintype.card V)
    {w : W} (nw : w≠0) (v : V) : (fibres f w v).card=2 := by
  apply Eq.symm
  apply (sum_eq_sum_iff_of_le (s:=univ) (fun v _ => fibre_lower good nw v)).mp _ v (mem_univ _)
  rw [fibre_total,eq]; simp [mul_comm]

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.derivative
#print axioms Green51ReciprocalLabels.coversDerivatives
#print axioms Green51ReciprocalLabels.fibres
#print axioms Green51ReciprocalLabels.weighted_fibres
#print axioms Green51ReciprocalLabels.fibre_total
#print axioms Green51ReciprocalLabels.fibre_lower
#print axioms Green51ReciprocalLabels.domain_lower
#print axioms Green51ReciprocalLabels.exact_two
