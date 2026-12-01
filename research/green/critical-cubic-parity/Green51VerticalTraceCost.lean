import Green51CriticalOddKernel

/-! # counting vertical kernel witnesses in the punctured coefficient sample -/

open scoped Pointwise

open Finset Green51FibreBalance Green51RandomCubicWindow
open scoped Classical

namespace Green51CriticalCubicParity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem one_vertical (y : K) (ny : y≠0) :
    2*((rowSet (0,y) 0).card:ℤ)=Fintype.card (Kˣ×K)-(Fintype.card K:ℤ) := by
  rw [rowSet,fibre_identity]
  have ch : (∑ x,sign (traceValue (0,y) x))=charSum (0:K) y := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [ch,bias]
  simp [ny,Green51FibreBalance.sign_zero]
  <;> ring

theorem vertical_rate (I : Type*) [Fintype I] (y : K) (ny : y≠0) :
    ((event I (0,y) 0).card:ℚ)/Fintype.card (I → Kˣ×K) ≤ (1/2:ℚ)^Fintype.card I := by
  have h : 2*((rowSet (0,y) 0).card:ℚ)=Fintype.card (Kˣ×K)-(Fintype.card K:ℚ) := by exact_mod_cast one_vertical y ny
  have pos : (0:ℚ)<Fintype.card (Kˣ×K) := by exact_mod_cast Fintype.card_pos
  have small : ((rowSet (0,y) 0).card:ℚ)/Fintype.card (Kˣ×K) ≤ 1/2 := by
    apply (div_le_iff₀ pos).mpr
    linarith [show (0:ℚ) ≤ Fintype.card K by positivity]
  simp only [event,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_pi,Nat.cast_pow,←div_pow]
  gcongr

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.one_vertical
#print axioms Green51CriticalCubicParity.vertical_rate
