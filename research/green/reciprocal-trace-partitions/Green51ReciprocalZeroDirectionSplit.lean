import Green51InverseKernelTranslations
import Green51RegularDirectionCounts
import Green51ReciprocalExceptionalFibres
import Green51ReciprocalCubeSpectrum

/-! # Splitting the reciprocal zeros by direction rank -/

open scoped Pointwise

open Finset
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem regular_zero_set (s : ℕ) (h : Fin s → K) (reg : numerator s h≠0) :
    univ.filter (fun x => cubeSum (fun y : K => y⁻¹) s h x=0)=
      if cubeSum (fun y : K => y⁻¹) s h 0=0 then zeros s h else ∅ := by
  classical
  ext x
  have eq (hz : subspaceMap s h x=0) : cubeSum (fun y : K => y⁻¹) s h x=
      cubeSum (fun y : K => y⁻¹) s h 0 := by
    simpa only [zero_add] using cube_translate (fun y : K => y⁻¹) s h 0 x hz
  by_cases hz : subspaceMap s h x=0
  · by_cases orig : cubeSum (fun y : K => y⁻¹) s h 0=0 <;>
      simp only [mem_filter,mem_univ,true_and,orig,ite_true,ite_false,mem_zeros,hz,
        eq hz,notMem_empty,iff_self]
  · have nv := (reciprocal_off_kernel s h x hz).trans_ne (div_ne_zero reg hz)
    by_cases orig : cubeSum (fun y : K => y⁻¹) s h 0=0 <;>
      simp only [mem_filter,mem_univ,true_and,orig,ite_true,ite_false,mem_zeros,hz,nv,
        notMem_empty,iff_self]

noncomputable def exceptionalCount (K : Type*) [Field K] [CharP K 2] [Fintype K] (s : ℕ) : ℕ :=
  ∑ h : Fin s → K,if numerator s h≠0 ∧ cubeSum (fun y : K => y⁻¹) s h 0=0 then 1 else 0

theorem exceptional_count_bound (s : ℕ) :
    exceptionalCount K (s+1) ≤ Fintype.card K^s*2^s := by
  classical
  unfold exceptionalCount
  rw [sum_directions]
  calc _ ≤ ∑ _ : Fin s → K, 2^s := by
             apply sum_le_sum
             intro h _
             rw [sum_boole]
             change (univ.filter (fun a : K => numerator (s+1) (Fin.cons a h)≠0 ∧
               cubeSum (fun y : K => y⁻¹) (s+1) (Fin.cons a h) 0=0)).card ≤ 2^s
             exact exceptional_choices s h
       _ = _ := by simp [Fintype.card_fun]

theorem zero_components (s : ℕ) :
    zeroCount K s+Fintype.card K*regularCount K s =
      Fintype.card K^(s+1)+2^s*exceptionalCount K s := by
  classical
  unfold zeroCount regularCount exceptionalCount
  rw [mul_sum,mul_sum,←sum_add_distrib]
  have unit_count : (∑ _ : Fin s → K,Fintype.card K)=Fintype.card K^(s+1) := by
    simp [Fintype.card_fun,pow_succ]
  rw [←unit_count,←sum_add_distrib]
  apply sum_congr rfl
  intro h _
  by_cases dep : numerator s h=0
  · have kill := dependent_cube (fun y : K => y⁻¹) s h
    simp [dep,fun x => kill x dep]
  · rw [regular_zero_set s h dep]
    by_cases z : cubeSum (fun y : K => y⁻¹) s h 0=0 <;>
      simp [z,dep,regular_kernel_card s h dep,add_comm]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.regular_zero_set
#print axioms Green51ReciprocalCubes.exceptional_count_bound
#print axioms Green51ReciprocalCubes.zero_components
