import HosoyaQuinticRadicals
import HosoyaElevenAdicRatio

/-! Coordinates for the two torus elements and for the Lagarias sequence. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses

/-- A and B are the two notebook torus values at the chosen square root of five. -/
theorem torus_coordinates :
    (2*phi-1)^2=5 ∧ QuinticTests.torusValue (2*phi-1) false=A ∧
    QuinticTests.torusValue (2*phi-1) true=B := by
  have rel : phi^2=phi+1 := by
    simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  refine ⟨by linear_combination 4*rel,?_,?_⟩ <;> norm_num [QuinticTests.torusValue,A,B] <;> ring

/-- In the notation r and q of Moree and Stevenhagen, A*r=1 and B*q=r. -/
theorem lagarias_coordinates :
    A*(-phi^2)=1 ∧ B*((1-3*phi)^2/(-11))= -phi^2 := by
  have rel : phi^2=phi+1 := by
    simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  constructor
  · unfold A
    linear_combination (1-phi)*rel
  · unfold B
    field_simp
    ring_nf
    simp only [show phi^3 = phi*phi^2 by ring,rel]
    ring_nf
    rw [rel]
    ring

#print axioms torus_coordinates
#print axioms lagarias_coordinates
end Arxiv.«2211.10788».HosoyaRadicalClasses
