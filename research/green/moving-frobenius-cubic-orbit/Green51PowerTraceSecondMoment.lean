import Green51TracePairOrthogonality

/-! # the exact second moment of the trace transform of a finite list -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {K A : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] [Fintype A]

noncomputable def transform (f : A → K) (c : K) : ℤ := ∑ x,additive (f x*c)

theorem parseval (f : A → K) : (∑ c : K,transform f c^2)=
    ∑ x : A,(((univ.filter (fun y : A => f y=f x)).card:ℤ)*Fintype.card K) := by
  classical
  have pair (x y : A) : (∑ c : K,additive (f x*c)*additive (f y*c))=
      if f y=f x then (Fintype.card K:ℤ) else 0 := by
    simp_rw [←additive_sum,←add_mul]
    rw [orthogonal]
    have eq : f x+f y=0 ↔ f y=f x := by
      constructor
      · intro h
        have h' := congrArg (f x+·) h
        simpa only [←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] using h'
      · rintro h; rw [h,CharTwo.add_self_eq_zero]
    simp only [eq]
  calc
    _ = ∑ c : K, ∑ x : A, ∑ y : A,additive (f x*c)*additive (f y*c) := by
      apply sum_congr rfl
      intro c _
      simp only [transform,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ x : A, ∑ y : A, ∑ c : K,additive (f x*c)*additive (f y*c) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      simp_rw [pair]
      simp [←sum_filter]

theorem energy_cap (f : A → K) (d : ℕ)
    (cap : ∀ b : K,(univ.filter (fun x : A => f x=b)).card ≤ d) :
    (∑ c : K,transform f c^2) ≤ (Fintype.card A:ℤ)*d*Fintype.card K := by
  rw [parseval]
  calc
    _ ≤ ∑ _ : A,(d:ℤ)*Fintype.card K := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap (f x)) (by positivity)
    _ = _ := by simp [mul_assoc]

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.parseval
#print axioms Green51FrobeniusCubicOrbit.energy_cap
