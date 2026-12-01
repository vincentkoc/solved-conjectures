import Green51QuarticPolynomialBudget

/-! # The size obstruction for a complete quartic graph cover -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

theorem logarithmic_obstruction {m k : ℕ} {B : ℕ} (hm : 2 ≤ m) (available : k ≤ 2^B)
    (budget : (2^m-1)*2^m ≤ 2^k*(k*(2^m-1)+2^m*2^B)) :
    m ≤ k+B+1 := by
  have pos : 0 < 2^m := pow_pos (by decide) _
  have cmp : k*(2^m-1)+2^m*2^B ≤ (2^B+2^B)*2^m := by
    rw [add_mul]
    apply Nat.add_le_add (Nat.mul_le_mul available (Nat.sub_le ..))
    exact (Nat.mul_comm _ _).le
  have v : 2^m-1 ≤ 2^(k+B+1) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc (2^m-1)*2^m ≤ _ := budget
         _ ≤ 2^k*((2^B+2^B)*2^m) := Nat.mul_le_mul_left _ cmp
         _ = 2^(k+B+1)*2^m := by rw [pow_succ,pow_add];ring
  by_contra! lim
  have lo : 2^(k+B+1+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 1 < 2^(k+B+1) := one_lt_pow₀ (by decide) (by omega)
  rw [pow_succ] at lo
  omega

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem necessary_size {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (P : Fin k → K[X]) (deg : ∀ i,(P i).natDegree ≤ 4)
    (covers : ∀ h : K,h≠0 → ∀ v : K,∃ i x,(P i).eval x+(P i).eval (x+h)=v) :
    m/4 ≤ k+2 := by
  classical
  have em : missed (fun i x => (P i).eval x)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨h,v⟩ hp
    obtain ⟨ne,no⟩ := (mem_missed _ h v).mp hp
    obtain ⟨i,x,eq⟩ := covers h ne v
    exact no i ⟨x,eq⟩
  by_contra! small
  have cap : k ≤ 2^((3*m+3)/4+1) := by
    have p : (3*m+3)/4+1 < 2^((3*m+3)/4+1) := Nat.lt_two_pow_self
    omega
  have raw := elementary_budget dim odd P deg
  rw [em,card_empty,zero_add] at raw
  have lim := logarithmic_obstruction (by omega : 2 ≤ m) cap raw
  omega

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.logarithmic_obstruction
#print axioms Green51QuarticGraphs.necessary_size
