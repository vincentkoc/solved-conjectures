import CunninghamJonesQuinticActualGroups

/-! The remaining rational-root exceptions correspond to integral points on a
fixed squarefree quintic whose second coordinate is a power of two. -/
namespace CunninghamChain.QuinticRunge
open Polynomial JonesRootLifts Module Filter
open scoped Classical
noncomputable section

def curvePolynomial (R : Type*) [CommRing R] : R[X] := -3*(X^5+X^4+X^3+X^2+X)-2

theorem curve_degree : (curvePolynomial ℚ).natDegree=5 := by
  unfold curvePolynomial
  compute_degree!

theorem curve_separable : (curvePolynomial ℚ).Separable := by
  apply (separable_def' _).mpr
  let A : ℚ[X] := 2250*X^3-3600*X^2+9990*X-7567
  let B : ℚ[X] := -450*X^4+630*X^3-1962*X^2+1157*X-125
  have identity : A*curvePolynomial ℚ+B*derivative (curvePolynomial ℚ)=C (15509:ℚ) := by
    simp [A,B,curvePolynomial,derivative_add,derivative_mul,derivative_sub,derivative_neg,derivative_pow,map_ofNat]
    ring
  refine ⟨C (1/15509)*A,C (1/15509)*B,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,identity,←map_mul]
  norm_num

private theorem constant_three (t : ℕ) (odd : Odd t) :
    3*(jonesConstant t:ℤ)=2*((2:ℤ)^t+1) := by
  have dv : 3 ∣ 2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have e := Nat.div_mul_cancel dv
  exact_mod_cast (show 3*jonesConstant t=2*(2^t+1) by unfold jonesConstant;omega)

theorem quintic_point_iff {t : ℕ} (odd : Odd t) :
    hasRoot t 5 ↔ ∃ x : ℤ,(curvePolynomial ℤ).eval x=((2:ℤ)^((t+1)/2))^2 := by
  let f := jonesSumPolynomial (jonesConstant t) 5
  have exp : ((2:ℤ)^((t+1)/2))^2=2*2^t := by
    rw [←pow_mul,show (t+1)/2*2=t+1 by obtain ⟨k,h⟩ := odd; omega,pow_succ,mul_comm]
  have rel (z : ℤ) : (curvePolynomial ℤ).eval z=((2:ℤ)^((t+1)/2))^2 ↔ f.eval z=0 := by
    simp [f,jonesSumPolynomial,Finset.sum_range_succ,curvePolynomial,exp]
    constructor <;> intro h <;> linarith only [h,constant_three t odd]
  constructor
  · rintro ⟨x,hx⟩
    have ev : aeval x f=0 := by rw [aeval_def,eval₂_eq_eval_map];exact hx
    obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic ((jonesSumPolynomial_shape ..).2 (by decide : 0<5)) ev
    rw [hz,aeval_def,eval₂_at_apply] at ev
    change (((f.eval z):ℤ):ℚ)=0 at ev
    exact ⟨z,(rel z).mpr (by exact_mod_cast ev)⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,Polynomial.IsRoot.map (f:=Int.castRingHom ℚ) (show f.IsRoot z from (rel z).mp hz)⟩

theorem eventual_full_of_point_bound (B : ℕ)
    (bound : ∀ (x : ℤ) (y : ℕ),(curvePolynomial ℤ).eval x=(y:ℤ)^2 → y≤B)
    {t : ℕ} (odd : Odd t) (large : 2*B<t) :
    Nonempty ((quintic t).Gal ≃* Equiv.Perm (Fin 5)) := by
  apply (quintic_groups odd).2
  intro exc
  obtain ⟨x,hx⟩ := (quintic_point_iff odd).mp exc
  have le := bound x (2^((t+1)/2)) (by simpa using hx)
  have grow := Nat.lt_two_pow_self (n:=(t+1)/2)
  omega

theorem diagonal_group : Nonempty ((quintic 5).Gal ≃* Equiv.Perm (Fin 4)) := by
  apply (quintic_groups (t:=5) (by decide)).1
  apply (quintic_point_iff (t:=5) (by decide)).mpr
  use -2
  norm_num [curvePolynomial]

#print axioms curve_separable
#print axioms quintic_point_iff
#print axioms eventual_full_of_point_bound
#print axioms diagonal_group
end
end CunninghamChain.QuinticRunge
