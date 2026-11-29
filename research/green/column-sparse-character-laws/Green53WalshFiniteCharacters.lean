import Green53WalshSubsetMass

/-! # Orthogonality and signed phases of binary parity rows -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def form (r : V J) : V J →ₗ[F] F where
  toFun x := ∑ j,r j*x j
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [mul_left_comm,Finset.mul_sum]

theorem form_single (r : V J) (i : J) : form r (Pi.single i 1)=r i := by
  classical
  simp [form,Pi.single_apply,mul_ite]

noncomputable def character (r x : V J) : ℂ := Green51Hadamard.sign (form r x)

theorem character_add (r s x : V J) : character (r+s) x = character r x * character s x := by
  simp [character,form,add_mul,sum_add_distrib,Green51Hadamard.sign_add]

theorem character_zero (x : V J) : character 0 x = 1 := by simp [character,form,Green51Hadamard.sign]

theorem product_character (T : Finset (V J)) (x : V J) :
    ∏ r∈T,character r x = character (∑ r∈T,r) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [character_zero]
  | insert r T hr ih => rw [prod_insert hr,sum_insert hr,character_add,ih]

theorem sum_character (r : V J) :
    ∑ x : V J,character r x = if r=0 then (2:ℂ)^Fintype.card J else 0 := by
  classical
  by_cases eq:r=0
  · subst r
    simp [character_zero,Fintype.card_fun,show Fintype.card F=2 by decide,V]
  · have nz : form r≠0 := by
      intro h
      apply eq
      funext j
      simpa [form_single] using LinearMap.congr_fun h (Pi.single j 1)
    rw [if_neg eq]
    have hz := Green51Hadamard.character_sum (form r)
    rw [if_neg nz] at hz
    unfold character
    exact_mod_cast hz

theorem signed_phase (r x : V J) (t : ℝ) :
    Complex.exp (Complex.I*(t:ℂ)*character r x) =
      Complex.I*(Real.sin t:ℂ)*character r x+(Real.cos t:ℂ) := by
  by_cases z : form r x=0
  · simpa [character,Green51Hadamard.sign,z,mul_comm,add_comm] using Complex.exp_mul_I (t:ℂ)
  · simpa [character,Green51Hadamard.sign,z,mul_comm,add_comm] using Complex.exp_mul_I (-(t:ℂ))
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.form
#print axioms Green53WalshSyndromeCounts.form_single
#print axioms Green53WalshSyndromeCounts.character
#print axioms Green53WalshSyndromeCounts.character_add
#print axioms Green53WalshSyndromeCounts.character_zero
#print axioms Green53WalshSyndromeCounts.product_character
#print axioms Green53WalshSyndromeCounts.sum_character
#print axioms Green53WalshSyndromeCounts.signed_phase
