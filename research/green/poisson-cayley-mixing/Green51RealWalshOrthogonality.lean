import Green53WalshFiniteCharacters
import Green53SparseCoordinateUniformity

/-! # Real parity rows and inversion on the binary cube -/

open scoped Pointwise

open Finset Green53BasisHoles Green53WalshSyndromeCounts
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

noncomputable def phase {n : ℕ} (r x : Cube n) : ℝ := (Green51Hadamard.sign (form r x):ℝ)

theorem phase_add {n : ℕ} (r x y : Cube n) : phase r (x+y)=phase r x*phase r y := by
  unfold phase;rw [map_add,Green51Hadamard.sign_add,Int.cast_mul]

theorem phase_symm {n : ℕ} (r x : Cube n) : phase r x=phase x r := by
  unfold phase
  have h : form r x=form x r := by simp [form,mul_comm]
  rw [h]

theorem phase_zero {n : ℕ} (r : Cube n) : phase r 0=1 := by
  simp [phase,Green51Hadamard.sign]

theorem phase_abs {n : ℕ} (r x : Cube n) : |phase r x|=1 := by
  unfold phase Green51Hadamard.sign;split_ifs <;> norm_num

theorem phase_sum {n : ℕ} (r : Cube n) : ∑ x,phase r x=if r=0 then (2:ℝ)^n else 0 := by
  classical
  by_cases zero : r=0
  · subst r
    simp [phase,form,Green51Hadamard.sign,Cube]
  have nz : form r≠0 := by
    intro eq;apply zero;funext i
    change r i=0
    rw [←form_single r i,eq];rfl
  have h := Green51Hadamard.character_sum (form r)
  rw [if_neg nz] at h
  rw [if_neg zero]
  unfold phase
  exact_mod_cast h

theorem phase_pair {n : ℕ} (x y : Cube n) :
    ∑ r,phase r x*phase r y=if x=y then (2:ℝ)^n else 0 := by
  simp_rw [←phase_add,phase_symm _ (x+y)]
  rw [phase_sum]
  have eq : x+y=0 ↔ x=y := by
    constructor
    · intro h
      calc x = (x+y)+y := by rw [add_assoc,ZModModule.add_self,add_zero]
           _ = y := by rw [h,zero_add]
    · rintro rfl;exact ZModModule.add_self _
  simp [eq]

noncomputable def fourier {n : ℕ} (f : Cube n→ℝ) (r : Cube n) : ℝ := ∑ x,f x*phase r x

theorem inversion {n : ℕ} (f : Cube n→ℝ) (x : Cube n) :
    ∑ r,fourier f r*phase r x=(2:ℝ)^n*f x := by
  classical
  unfold fourier
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,phase_pair]
  simp [mul_ite,mul_comm]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.phase
#print axioms Green51PoissonCayleyMixing.phase_add
#print axioms Green51PoissonCayleyMixing.phase_symm
#print axioms Green51PoissonCayleyMixing.phase_zero
#print axioms Green51PoissonCayleyMixing.phase_abs
#print axioms Green51PoissonCayleyMixing.phase_sum
#print axioms Green51PoissonCayleyMixing.phase_pair
#print axioms Green51PoissonCayleyMixing.fourier
#print axioms Green51PoissonCayleyMixing.inversion
