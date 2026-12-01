import Green51CubicTraceCover

/-! # Representation by a cubic graph as an odd-degree trace equation -/

open scoped Pointwise

open Green51FibreGraphs
open scoped Classical

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def cubic (u b a z x : K) := u*x^3+b*x^2+a*x+z

theorem derivative (u b a z h y : K) :
    cubic u b a z (h*y)+cubic u b a z (h*y+h) =
      u*h^3*(y^2+y+1)+b*h^2+a*h := by
  unfold cubic
  ring_nf
  reduce_mod_char!

theorem trace_hit_iff (u b a z h v : K) (nu : u≠0) (nh : h≠0)
    (odd : Algebra.trace F K 1=1) :
    (∃ x : K,cubic u b a z x+cubic u b a z (x+h)=v) ↔
      Algebra.trace F K ((v/h^3+b*h⁻¹+a*(h⁻¹)^2)/u)=1 := by
  let w := (v/h^3+b*h⁻¹+a*(h⁻¹)^2)/u
  have balance : u*h^3*w = v+b*h^2+a*h := by dsimp [w];field_simp
  have test : (∃ x : K,cubic u b a z x+cubic u b a z (x+h)=v) ↔ ∃ y : K,y^2+y=w+1 := by
    constructor
    · rintro ⟨x,hx⟩
      let y := x/h
      have hx' : h*y=x := by dsimp [y];field_simp
      rw [←hx',derivative] at hx
      refine ⟨y,mul_left_cancel₀ (mul_ne_zero nu (pow_ne_zero 3 nh)) ?_⟩
      calc u*h^3*(y^2+y) = (u*h^3*(y^2+y+1)+b*h^2+a*h)+(u*h^3+b*h^2+a*h) := by
             ring_nf;reduce_mod_char!
           _ = _ := by rw [hx,mul_add,balance];ring_nf
    · rintro ⟨y,hy⟩
      refine ⟨h*y,?_⟩
      have shift : w+1+1=w := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      rw [derivative,hy,shift,balance]
      ring_nf <;> reduce_mod_char!
  rw [test,←(Green51GoldForms.absolute_trace_test.2 (w+1)),map_add,odd]
  change Algebra.trace F K w+1=0 ↔ Algebra.trace F K w=1
  generalize Algebra.trace F K w=t
  exact (by decide : ∀ t : F,t+1=0 ↔ t=1) t

end Green51CubicOmissions

#print axioms Green51CubicOmissions.derivative
#print axioms Green51CubicOmissions.trace_hit_iff
