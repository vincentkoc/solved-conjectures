import Green33ProperSupportFloor

/-! Removing one label gives the exact minimum of the real sum-row program
among profiles that vanish somewhere, in every finite abelian group of order at least three. -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def omitOne (a x : G) : ℝ := if x=a then 0 else 1

omit [AddCommGroup G] in
theorem omit_mass (a : G) : ∑ x,omitOne a x=(Fintype.card G:ℝ)-1 := by
  have term (x:G) : omitOne a x=1-(if x=a then (1:ℝ) else 0) := by by_cases eq:x=a <;> simp [omitOne,eq]
  simp only [term,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,if_true]

theorem omit_row (a z : G) :
    row (omitOne a) z=(Fintype.card G:ℝ)-2+(if z=a+a then 1 else 0) := by
  let I (u x : G) : ℝ := if x=u then 1 else 0
  have turn (x : G) : z-x=a ↔ x=z-a := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm x a,eq_comm]
  have term (x:G) : omitOne a x*omitOne a (z-x)=1-I a x-I (z-a) x+(if x=a then I (z-a) a else 0) := by
    dsimp only [omitOne,I]
    simp only [turn x]
    split_ifs <;> grind
  have dup : a=z-a ↔ z=a+a := by rw [eq_sub_iff_add_eq,eq_comm]
  simp only [row,term,sum_add_distrib,sum_sub_distrib,I,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,nsmul_eq_mul,mul_one,dup]
  ring

omit [DecidableEq G] in
theorem scale_row (w : G→ℝ) (c : ℝ) (z : G) :
    row (fun x=>c*w x) z=c^2*row w z := by
  simp only [row,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem missing_class_bound (w : G→ℝ) (a : G) (missing : w a=0)
    (floor : ∀ z,2≤row w z) :
    2*((Fintype.card G:ℝ)-1)^2 ≤ ((Fintype.card G:ℝ)-2)*(∑ x,w x)^2 := by
  let S := (univ:Finset G).erase a
  have onS (x:G) (no:x∉S) : w x=0 := by
    have eq : x=a := by simpa [S] using no
    simpa [eq] using missing
  have h:=support_floor S w 2 onS floor
  have size : (S.card:ℝ)=(Fintype.card G:ℝ)-1 := by
    dsimp only [S]
    rw [card_erase_of_mem (mem_univ a),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [size] at h
  linarith only [h]

theorem missing_class_minimum (a : G) (order : 3≤Fintype.card G) :
    IsLeast {m:ℝ | ∃ w:G→ℝ, (∀ x,0≤w x) ∧ w a=0 ∧ (∀ z,2≤row w z) ∧ (∑ x,w x)^2=m}
      (2*((Fintype.card G:ℝ)-1)^2/((Fintype.card G:ℝ)-2)) := by
  let N : ℝ := Fintype.card G
  let c := Real.sqrt (2/(N-2))
  have pos : 0<N-2 := by
    have h : (3:ℝ)≤N := by dsimp only [N]; exact_mod_cast order
    linarith
  have square : c^2=2/(N-2) := Real.sq_sqrt (by positivity)
  have cap : c^2*(N-2)=2 := by rw [square,div_mul_cancel₀ _ pos.ne']
  constructor
  · refine ⟨fun x=>c*omitOne a x,fun x=>mul_nonneg (Real.sqrt_nonneg _) (by simp [omitOne];split <;> norm_num),
      by simp [omitOne],?_,?_⟩
    · intro z
      rw [scale_row,omit_row]
      change 2≤c^2*(N-2+(if z=a+a then 1 else 0))
      rw [mul_add,cap]
      split <;> nlinarith only [sq_nonneg c]
    · rw [←mul_sum,omit_mass,mul_pow,square]
      change 2/(N-2)*(N-1)^2=2*(N-1)^2/(N-2)
      ring
  · rintro m ⟨w,_,hole,floor,rfl⟩
    exact (div_le_iff₀ pos).mpr (by simpa only [mul_comm] using missing_class_bound w a hole floor)

#print axioms omit_mass
#print axioms omit_row
#print axioms scale_row
#print axioms missing_class_bound
#print axioms missing_class_minimum
end Green33SupportProfile
