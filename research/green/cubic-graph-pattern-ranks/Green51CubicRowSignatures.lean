import Green51CubicTraceInBothParities
import Green51ReciprocalRelationTests

/-! # the exact affine binary hit pattern for an entire derivative row -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def flag (u : I → K) (L : I → K →+ K) (h y : K) (i : I) : F :=
  Algebra.trace F K ((y+L i h)/(u i*h^3))+Algebra.trace F K 1+1

theorem flag_hit (u z : I → K) (L : I → K →+ K) (h y : K) (i : I) (nu : u i≠0) (nh : h≠0) :
    flag u L h y i=1 ↔ ∃ x,shear (u i) (L i) (z i) x+shear (u i) (L i) (z i) (x+h)=y := by
  rw [parity_trace _ _ _ _ _ nu nh]
  exact (by decide : ∀ a b : F,a+b+1=1 ↔ a=b) _ _

theorem row_flag (u : I → K) (L : I → K →+ K) {h : K} (nh : h≠0) (t : K) :
    flag u L h (t*h^3)=rightMap u 0 0 t+flag u L h 0 := by
  ext i
  change Algebra.trace F K ((t*h^3+L i h)/(u i*h^3))+_+1 =
    Algebra.trace F K ((t+(0:I → K) i*0+(0:I → K) i*0^2)/u i)+(Algebra.trace F K ((0+L i h)/(u i*h^3))+_+1)
  simp only [Pi.zero_apply,zero_mul,add_zero,zero_add]
  rw [add_div,map_add,show t*h^3/(u i*h^3)=t/u i by rw [mul_div_mul_right _ _ (pow_ne_zero _ nh)]]
  abel

theorem attainable_flags (u : I → K) (L : I → K →+ K) {h : K} (nh : h≠0) (w : I → F) :
    (∃ y,flag u L h y=w) ↔ ∀ S : Finset I,(∑ i∈S,(u i)⁻¹)=0 → ∑ i∈S,(w i-flag u L h 0 i)=0 := by
  have equiv : (∃ y,flag u L h y=w) ↔ w-flag u L h 0∈(rightMap u 0 0).range := by
    constructor
    · rintro ⟨y,eq⟩
      refine ⟨y/h^3,(eq_sub_iff_add_eq).mpr ?_⟩
      rw [←row_flag _ _ nh,div_mul_cancel₀ _ (pow_ne_zero _ nh)]
      exact eq
    · rintro ⟨t,ht⟩
      exact ⟨t*h^3,(row_flag _ _ nh t).trans ((eq_sub_iff_add_eq).mp ht)⟩
  rw [equiv,right_range]
  rfl

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.flag_hit
#print axioms Green51CubicRelationRanks.row_flag
#print axioms Green51CubicRelationRanks.attainable_flags
