import Green51BinomialSliceMixture

/-! # The variance cost of transferring to one cardinality slice -/

open scoped Pointwise

namespace Green51SliceThreshold
open Finset

theorem successor_mass (m j : ℕ) (p : ℝ) :
    ((j:ℝ)+1)*mass (m+1) (j+1) p=((m:ℝ)+1)*p*mass m j p := by
  have choose : ((m+1).choose (j+1):ℝ)*(j+1)=(m+1:ℝ)*m.choose j := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  simp only [mass,Nat.succ_sub_succ_eq_sub,pow_succ]
  linear_combination (p^j*p*(1-p)^(m-j))*choose

theorem second_factorial (m : ℕ) (p : ℝ) :
    ∑ j∈range (m+1), (j:ℝ)*(j-1)*mass m j p=(m:ℝ)*((m:ℝ)-1)*p^2 := by
  cases m with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ,add_sub_cancel_right]
    calc
      _ = ∑ j∈range (n+1),(((n:ℝ)+1)*p)*((j:ℝ)*mass n j p) := by
        apply sum_congr rfl
        intro j _
        linear_combination (j:ℝ)*successor_mass n j p
      _ = _ := by rw [←mul_sum,first_mass]; ring

theorem size_variance (m : ℕ) (p : ℝ) :
    ∑ j∈range (m+1),((j:ℝ)-(m:ℝ)*p)^2*mass m j p=(m:ℝ)*p*(1-p) := by
  let u := (m:ℝ)*p
  calc
    _ = (∑ j∈range (m+1),(j:ℝ)*(j-1)*mass m j p) +
        (1-2*u)*(∑ j∈range (m+1),(j:ℝ)*mass m j p) + u^2*(∑ j∈range (m+1),mass m j p) := by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [u]
      ring
    _ = _ := by rw [second_factorial,first_mass,total_mass]; dsimp [u]; ring

end Green51SliceThreshold

#print axioms Green51SliceThreshold.successor_mass
#print axioms Green51SliceThreshold.second_factorial
#print axioms Green51SliceThreshold.size_variance
