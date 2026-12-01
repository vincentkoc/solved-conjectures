import Green51VerticalOmissionCovers
import Green51GoldForms

/-! # Covering every binary derivative value with three scaled Gold cubics -/

open scoped Pointwise

open Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51PunctureUnions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem cubic_hit (c h v : K) (nc : c ≠ 0) (nh : h ≠ 0)
    (one : Algebra.trace F K 1=0) (tr : Algebra.trace F K (c*(v/h^3))=0) :
    ∃ x : K,x^3/c+(x+h)^3/c=v := by
  have hit : Algebra.trace F K (c*(v/h^3)+1)=0 := by rw [map_add,tr,one,zero_add]
  obtain ⟨y,eq⟩ := (Green51GoldForms.absolute_trace_test.2 _).mp hit
  have poly : (h*y)^3+(h*y+h)^3=h^3*(y^2+y+1) := by
    ring_nf
    reduce_mod_char!
  refine ⟨h*y,?_⟩
  rw [←add_div,poly,eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  field_simp

theorem three_field_sheets (b : K) (nb : b ≠ 0) (bc : 1+b ≠ 0)
    (one : Algebra.trace F K 1=0) :
    hits (fun (i : Fin 3) (x : K) => x^3/(![1,b,1+b] i)) := by
  intro h nh v
  let Q := Algebra.trace F K
  let z := v/h^3
  by_cases a : Q (1*z)=0
  · obtain ⟨x,e⟩ := cubic_hit 1 h v one_ne_zero nh one a
    exact ⟨0,x,e⟩
  by_cases d : Q (b*z)=0
  · obtain ⟨x,e⟩ := cubic_hit b h v nb nh one d
    exact ⟨1,x,e⟩
  have bit : ∀ w : F,w ≠ 0 → w=1 := by decide
  have s : Q ((1+b)*z)=0 := by rw [add_mul,map_add,bit _ a,bit _ d,CharTwo.add_self_eq_zero]
  obtain ⟨x,e⟩ := cubic_hit (1+b) h v bc nh one s
  exact ⟨2,x,e⟩

end Green51PunctureUnions

#print axioms Green51PunctureUnions.cubic_hit
#print axioms Green51PunctureUnions.three_field_sheets
