import Green51DirectionNullity

/-! # The character square identity for balanced derivatives -/

namespace Green51FibreBalance
open Finset
open scoped Classical
abbrev F := ZMod 2
def sign (z : F) : ℤ := if z = 0 then 1 else -1
theorem sign_sum : ∀ a b : F, sign (a+b) = sign a*sign b := by decide
theorem sign_zero : sign 0 = 1 := by decide
theorem sign_one : sign 1 = -1 := by decide
theorem shifted_sum_zero {T : Type*} [AddCommGroup T] [Fintype T] (v : T) (s : T → ℤ)
    (h : ∀ x, s (v+x) = -s x) : ∑ x, s x = 0 := by
  have eq := Equiv.sum_comp (Equiv.addLeft v) s
  change (∑ x, s (v+x)) = ∑ x, s x at eq
  simp only [h, sum_neg_distrib] at eq
  omega
variable {W G : Type*} [AddCommGroup W] [AddCommGroup G] [Module F W] [Module F G] [Fintype W] [Fintype G]
theorem linear_zero (l : G →ₗ[F] F) (ne : l ≠ 0) : ∑ x, sign (l x) = 0 := by
  classical
  obtain ⟨v, nz⟩ := Function.ne_iff.mp (show (l : G → F) ≠ 0 from fun e => ne (LinearMap.ext fun x => congrFun e x))
  have one : l v = 1 := (show ∀ i : F, i ≠ 0 → i = 1 by decide) _ nz
  exact shifted_sum_zero v _ (fun x => by rw [map_add, one, sign_sum, sign_one, neg_one_mul])

theorem dual_delta [Fintype (Module.Dual F G)] (v : G) :
    (∑ l : Module.Dual F G, sign (l v)) = if v = 0 then (Fintype.card (Module.Dual F G) : ℤ) else 0 := by
  classical
  by_cases e : v = 0
  · simp [e, sign_zero]
  rw [if_neg e]
  obtain ⟨t, one⟩ := Module.Projective.exists_dual_eq_one F e
  exact shifted_sum_zero t _ (fun j => by rw [LinearMap.add_apply, one, sign_sum, sign_one, neg_one_mul])

theorem sum_by_value [DecidableEq G] (f : W → G) (s : G → ℤ) :
    ∑ w, s (f w) = ∑ g, (((univ.filter fun w => f w = g).card : ℤ)*s g) := by
  classical
  calc
    _ = ∑ w, ∑ g, if f w = g then s g else 0 := by simp
    _ = ∑ g, ∑ w, if f w = g then s g else 0 := sum_comm
    _ = _ := by simp [sum_ite]

theorem square [DecidableEq G] (f : W → G) (k : ℕ)
    (balanced : ∀ h : W, h ≠ 0 → ∀ v : G, (univ.filter fun x => f x+f (x+h) = v).card = k)
    (l : G →ₗ[F] F) (ne : l ≠ 0) : (∑ x, sign (l (f x)))^2 = Fintype.card W := by
  classical
  have row (h : W) : (∑ x, sign (l (f x+f (x+h)))) = if h = 0 then (Fintype.card W : ℤ) else 0 := by
    by_cases e : h = 0
    · simp [e, ZModModule.add_self, sign_zero]
    · rw [if_neg e, sum_by_value (fun x => f x+f (x+h)) (fun z => sign (l z))]
      simp only [balanced h e, ← mul_sum, linear_zero l ne, mul_zero]
  calc
    _ = ∑ x, ∑ y, sign (l (f x+f y)) := by simp [sq, sum_mul, mul_sum, map_add, sign_sum, mul_comm]
    _ = ∑ x, ∑ h, sign (l (f x+f (x+h))) := by
      apply sum_congr rfl; intro x _
      exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => sign (l (f x+f y)))).symm
    _ = ∑ h, ∑ x, sign (l (f x+f (x+h))) := sum_comm
    _ = _ := by simp only [row]; simp
end Green51FibreBalance

#print axioms Green51FibreBalance.F
#print axioms Green51FibreBalance.sign
#print axioms Green51FibreBalance.sign_sum
#print axioms Green51FibreBalance.sign_zero
#print axioms Green51FibreBalance.sign_one
#print axioms Green51FibreBalance.shifted_sum_zero
#print axioms Green51FibreBalance.linear_zero
#print axioms Green51FibreBalance.dual_delta
#print axioms Green51FibreBalance.sum_by_value
#print axioms Green51FibreBalance.square
