import CunninghamJonesQuinticArithmeticLaws
import CunninghamJonesQuinticResolventData

/-! Linear and quadratic divisors can be excluded by a check of two
coefficients in the observation field. -/
namespace CunninghamChain.QuinticRunge
open Polynomial
noncomputable section

def coeffPoly {K : Type*} [CommRing K] (l : List K) : K[X] := horner C X l

def quadPair {K : Type*} [CommRing K] (u v : K) : List K → K×K
  | [] => (0,0)
  | a::l => let w := quadPair u v l; (a+v*w.2,w.1+u*w.2)

private def quad {K : Type*} [CommRing K] (u v : K) : K[X] := X^2-C u*X-C v

private theorem pair_mod {K : Type*} [CommRing K] (u v : K) (l : List K) :
    quad u v ∣ coeffPoly l-(C (quadPair u v l).1+C (quadPair u v l).2*X) := by
  induction l with
  | nil => simp [coeffPoly,horner,quadPair]
  | cons a l ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨X*q+C (quadPair u v l).2,?_⟩
    change C a+X*coeffPoly l-(C (a+v*(quadPair u v l).2)+C ((quadPair u v l).1+u*(quadPair u v l).2)*X)=_
    simp only [map_add,map_mul,quad] at hq ⊢
    linear_combination X*hq

theorem coeffPoly_eval {K : Type*} [CommRing K] (l : List K) (a : K) :
    (coeffPoly l).eval a=horner id a l := by
  induction l with
  | nil => simp [coeffPoly,horner]
  | cons c l ih =>
    change (C c+X*coeffPoly l).eval a=_
    simp [eval_add,eval_mul,ih,horner]

private theorem monic_two {K : Type*} [Field K] {q : K[X]} (mon : q.Monic) (d : q.natDegree=2) :
    q=quad (-q.coeff 1) (-q.coeff 0) := by
  have e := q.as_sum_range_C_mul_X_pow
  rw [d] at e
  have top : q.coeff 2=1 := d ▸ mon.coeff_natDegree
  simpa [Finset.sum_range_succ,top,quad,add_comm,add_left_comm,add_assoc] using e

theorem no_small_modular_factor {K : Type*} [Field K] (l : List K)
    (lin : ∀ a,horner id a l≠0) (quadr : ∀ u v,quadPair u v l≠(0,0))
    {q : K[X]} (mon : q.Monic) (dv : q ∣ coeffPoly l) :
    q.natDegree≠1 ∧ q.natDegree≠2 := by
  constructor
  · intro d
    have val : q.eval (-q.coeff 0) ∣ (coeffPoly l).eval (-q.coeff 0) := eval_dvd dv
    have zero : q.eval (-q.coeff 0)=0 := by rw [mon.eq_X_add_C d];simp
    rw [zero,zero_dvd_iff,coeffPoly_eval] at val
    exact lin _ val
  · intro d
    let u := -q.coeff 1
    let v := -q.coeff 0
    have eq : q=quad u v := monic_two mon d
    obtain ⟨a,b,h⟩ : ∃ a b,quadPair u v l=(a,b) := ⟨_,_,rfl⟩
    have rem := pair_mod u v l
    rw [h,←eq] at rem
    have dv' : q ∣ C a+C b*X := by simpa using dvd_sub dv rem
    have z : C a+C b*X=0 := by
      by_contra nz
      have lo := natDegree_le_of_dvd dv' nz
      have hi : (C a+C b*X).natDegree ≤ 1 := by rw [add_comm];exact natDegree_linear_le
      omega
    have ha := congrArg (fun f : K[X] => f.coeff 0) z
    have hb := congrArg (fun f : K[X] => f.coeff 1) z
    simp at ha hb
    exact quadr u v (by simpa [ha,hb] using h)

end
#print axioms no_small_modular_factor
end CunninghamChain.QuinticRunge
