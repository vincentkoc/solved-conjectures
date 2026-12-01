import Erdos722AnchorExtensionFibers

/-! The number of allowed next coordinates is the extension degree gained
by adjoining that coordinate. Each allowed choice has the same fiber size. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K L : Type*} [Field K] [Field L]

def oldInNew (A : Set K) (x : K) : Subfield.closure A →+* Subfield.closure (insert x A) :=
  Subfield.inclusion (Subfield.closure_mono (Set.subset_insert x A))

noncomputable def nextDegree (A : Set K) (x : K) : ℕ :=
  letI : Algebra (Subfield.closure A) (Subfield.closure (insert x A)) := (oldInNew A x).toAlgebra
  Module.finrank (Subfield.closure A) (Subfield.closure (insert x A))

theorem degree_step (A : Set K) (x : K) :
    nextDegree A x*Module.finrank (Subfield.closure (insert x A)) K=Module.finrank (Subfield.closure A) K := by
  let S := Subfield.closure A
  let T := Subfield.closure (insert x A)
  let : Algebra S T := (oldInNew A x).toAlgebra
  have : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq' rfl
  exact Module.finrank_mul_finrank S T K

variable [Fintype K] [Fintype L]
theorem field_options_card (A : Set K) (f : K →+* L) (x : K) :
    (fieldOptions A f x).card=nextDegree A x := by
  classical
  let U := {h : K →+* L // matchesValues A f h}
  have : Finite (K →+* L) := Finite.of_injective (fun g : K →+* L ↦ (g : K → L)) DFunLike.coe_injective
  let ev (h : U) := h.val x
  have fibres := Nat.card_congr (Equiv.sigmaFiberEquiv ev)
  rw [Nat.card_sigma] at fibres
  have term (z : L) : Nat.card {h : U // ev h=z}=
      if z∈fieldOptions A f x then Module.finrank (Subfield.closure (insert x A)) K else 0 :=
    option_fiber_count A f x z
  simp_rw [term] at fibres
  rw [←sum_filter,sum_const,nsmul_eq_mul] at fibres
  simp only [filter_mem_eq_inter,univ_inter] at fibres
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R:=Subfield.closure (insert x A)) (M:=K))
  exact (fibres.trans (valid_field_count A f)).trans (degree_step A x).symm

#print axioms oldInNew
#print axioms nextDegree
#print axioms degree_step
#print axioms field_options_card
end Erdos722.SublineInterpolation
