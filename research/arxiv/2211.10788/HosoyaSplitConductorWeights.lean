import HosoyaOddPrimaryTruncations

/-! The two Möbius terms at a prime-power level in the split Lagarias sieve. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset OddHosoyaAction
noncomputable section

/-- At conductor p^(t+1) the short radical order has exponent either t+1
(Möbius coefficient one) or t (Möbius coefficient minus one). -/
def levelWeight (p t : ℕ) (shorter : Bool) : ℝ :=
  if shorter then -1/((p:ℝ)^(2*t+1)*(p^(t+1)).totient)
  else 1/((p:ℝ)^(2*(t+1))*(p^(t+1)).totient)

theorem paired_weight {p : ℕ} (hp : p.Prime) (t : ℕ) :
    levelWeight p t false + levelWeight p t true =
      -(1/(p:ℝ)^2)*(1/(p:ℝ)^3)^t := by
  have gt : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have nz : (p:ℝ)≠0 := by linarith
  have sn : (p:ℝ)-1≠0 := by linarith
  simp only [levelWeight,Bool.false_eq_true,if_false,if_true,Nat.totient_prime_pow_succ hp,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,div_pow,one_pow]
  rw [show 2*(t+1)=t*2+2 by omega,show 2*t+1=t*2+1 by omega,
    pow_add,pow_add,←pow_mul (p:ℝ) 3 t,show 3*t=t*3 by omega]
  simp only [pow_mul,pow_one]
  field_simp
  ring

/-- Total signed local mass in the finite conductor box p^k. -/
theorem local_box {p : ℕ} (hp : p.Prime) (k : ℕ) :
    1 + ∑ t ∈ range k, (levelWeight p t false + levelWeight p t true) = 1-truncMass p k := by
  have gt : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have nz : (p:ℝ)≠0 := by linarith
  have den : (p:ℝ)^3-1≠0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ gt (by decide : 3≠0)))
  induction k with
  | zero => simp [truncMass]
  | succ k ih =>
    rw [sum_range_succ,←add_assoc,ih,paired_weight hp]
    unfold truncMass fullMass
    rw [pow_succ (1/(p:ℝ)^3) k]
    generalize (1/(p:ℝ)^3)^k=x
    field_simp
    ring

#print axioms paired_weight
#print axioms local_box
end
end Arxiv.«2211.10788».HosoyaSplitDensity
