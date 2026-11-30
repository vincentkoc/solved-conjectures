import Erdos478EndpointPowerSubfields
import Mathlib.Algebra.BigOperators.Fin

/-! Square separation pays for the factor of two in the power-degree bound. -/
namespace Erdos478.MultiplicativeErasures
open Finset IntermediateField LocalSpacing Polynomial
noncomputable section

theorem doubled_prefix {s : ℕ} (k : Fin (s+1) → ℕ) (large : ∀ i,2<k i)
    (sep : ∀ i j,i<j → (k i)^2<k j) :
    2*(∏ i : Fin s,k i.castSucc)<k (Fin.last s) := by
  induction s with
  | zero => simpa using large (Fin.last 0)
  | succ s ih =>
    have pre := ih (fun i => k i.castSucc) (fun i => large _) (fun i j h =>
      sep _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    rw [Fin.prod_univ_castSucc,←Nat.mul_assoc]
    exact lt_of_le_of_lt (show _≤(k (Fin.last s).castSucc)^2 from
      by rw [pow_two];exact Nat.mul_le_mul_right _ pre.le)
      (sep _ _ (Fin.castSucc_lt_last _))

theorem separated_power_cancel {K : Type*} [Field K] [Algebra ℚ K]
    (E : IntermediateField ℚ K) {x P Q : K} (nx : x≠0) (np : P≠0) (nq : Q≠0)
    (pE : P∈E) (qE : Q∈E) (outside : ∀ m : ℕ,0<m → x^m∉E)
    {a b : ℕ} (eq : P*x^a=Q*x^b) : a=b ∧ P=Q := by
  have forbid (R S : K) (hR : R∈E) (hS : S∈E) (nS : S≠0) (u v : ℕ)
      (lt : u<v) (e : R*x^u=S*x^v) : False := by
    have dif : v=u+(v-u) := by omega
    rw [dif,pow_add] at e
    have can : R=S*x^(v-u) := mul_right_cancel₀ (pow_ne_zero u nx) (by linear_combination e)
    have div : x^(v-u)=R/S := (eq_div_iff nS).mpr (by rw [can,mul_comm])
    exact outside _ (by omega) (div ▸ E.div_mem hR hS)
  rcases lt_trichotomy a b with lt|same|gt
  · exact (forbid _ _ pE qE nq _ _ lt eq).elim
  · subst b
    exact ⟨rfl,mul_right_cancel₀ (pow_ne_zero a nx) eq⟩
  · exact (forbid _ _ qE pE np _ _ gt eq.symm).elim

#print axioms doubled_prefix
#print axioms separated_power_cancel
end
end Erdos478.MultiplicativeErasures
