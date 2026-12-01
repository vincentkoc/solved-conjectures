import Green51PolynomialObservationCells
import Green51CubicTraceKernel

/-! # positive image fibres and their exact normalized size -/

open scoped Pointwise

open Finset Green51FibreBalance Green51TwistedGraphs Green51CubicOmissions
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup V] [Module F V] [Fintype V]

theorem fibre_size (A : U →ₗ[F] V) (w : V) :
    (univ.filter (fun x => A x=w)).card=if w∈A.range then 2^Module.finrank F A.ker else 0 := by
  classical
  by_cases inside : w∈A.range
  · rw [if_pos inside,←zero_count A]
    obtain ⟨y,hy⟩ := inside
    apply Finset.card_bij' (fun x _ => x-y) (fun x _ => x+y)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hx).2,hy,sub_self]⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,(mem_filter.mp hx).2,hy,zero_add]⟩
    · intro x _;exact sub_add_cancel _ _
    · intro x _;exact add_sub_cancel_right _ _
  · rw [if_neg inside,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun x hx => inside ⟨x,(mem_filter.mp hx).2⟩

theorem image_mass (A : U →ₗ[F] V) (w : V) :
    mass A w=if w∈A.range then 1/(2:ℝ)^Module.finrank F A.range else 0 := by
  classical
  rw [mass,fibre_size]
  split
  · rw [Module.card_eq_pow_finrank (K := F),ZMod.card,←A.finrank_range_add_finrank_ker,pow_add]
    push_cast
    field_simp
  · simp

theorem image_lower {I : Type*} [Fintype I] (A : U →ₗ[F] (I → F)) {w : I → F} (hw : w∈A.range) :
    1/(2:ℝ)^Fintype.card I ≤ mass A w := by
  rw [image_mass,if_pos hw]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  simpa using Submodule.finrank_le A.range

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.fibre_size
#print axioms Green51FrobeniusCubicOrbit.image_mass
#print axioms Green51FrobeniusCubicOrbit.image_lower
