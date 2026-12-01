import Green51OddPolynomialCoverSpectrum

/-! # Sizes of the active vertical fibres of simultaneous omissions -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I : Type*} [Fintype I]

theorem shift_zero (L : K×K →ₗ[F] (I → F)) (s t : K) (active : L (s,t)=0) (v : K) :
    L (s,t+v)=vertical L v := by
  calc L (s,t+v)=L ((s,t)+(0,v)) := by simp
       _ = _ := by rw [map_add,active,zero_add];rfl

theorem fibre_size (L : K×K →ₗ[F] (I → F)) (s t : K) (active : L (s,t)=0) :
    (univ.filter (fun v : K => L (s,v)=0)).card=2^(Module.finrank F (vertical L).ker) := by
  classical
  rw [←zero_count (vertical L)]
  apply card_bij' (fun v _ => t+v) (fun v _ => t+v)
  · intro v hv
    have eq := shift_zero L s t active (t+v)
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at eq
    simpa only [mem_filter,mem_univ,true_and,←eq] using hv
  · intro v hv
    simpa only [mem_filter,mem_univ,true_and,shift_zero L s t active] using hv

  · intro v _;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · intro v _;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]

end Green51CubicRigidity

#print axioms Green51CubicRigidity.shift_zero
#print axioms Green51CubicRigidity.fibre_size
