import Erdos478ResultantRemainderStep
import Erdos478VerifiedGapFactorizations

/-! Dense Euclidean quotient certificates for modular Sylvester determinants. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial FrobeniusCertificates

def bound (v : List ℕ) := v.length-1

theorem poly_coeff {R : Type*} [CommSemiring R] (v : List ℕ) (n : ℕ) :
    (poly (R := R) v).coeff n = (v.getD n 0 : R) := by
  induction v generalizing n with
  | nil => simp [poly,val]
  | cons a v ih =>
    change ((a : R[X])+X*poly v).coeff n = _
    rw [show (a : R[X]) = C (a:R) by simp,coeff_add,coeff_C]
    cases n with
    | zero => simp
    | succ n => simp [coeff_X_mul,ih]

theorem poly_bound {R : Type*} [CommSemiring R] (v : List ℕ) :
    (poly (R := R) v).natDegree ≤ bound v := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h : v.length ≤ n := by unfold bound at hn; omega
  simp [poly_coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

def remainderVector (p : ℕ) (f g u : List ℕ) :=
  reduced (plus p f (scale p (negateCoeff p 1) (times p g u)))

theorem remainder_value {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (hp : 0 < p)
    (f g u : List ℕ) :
    poly (R := K) f = poly (remainderVector p f g u)+poly g*poly u := by
  unfold remainderVector poly
  rw [val_reduced,val_plus,val_scale,val_times,cast_negateCoeff (R := K[X]) p hp]
  push_cast
  ring

def parityFactor (p l : ℕ) := if Even l then 1 else negateCoeff p 1

theorem parity_value {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (hp : 0 < p) (l : ℕ) :
    (parityFactor p l : K) = (-1)^l := by
  unfold parityFactor
  split_ifs with h
  · simp [h.neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,cast_negateCoeff (R := K) p hp]
    simp

def extendValue (p m n e c v : ℕ) := (parityFactor p (m*n)*(c^(m-e)%p)*v)%p

theorem extend_value {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (hp : 0 < p)
    (m n e c v : ℕ) : (extendValue p m n e c v : K) = (-1)^(m*n)*(c:K)^(m-e)*(v:K) := by
  simp only [extendValue,←CharP.cast_eq_mod K p,Nat.cast_mul,Nat.cast_pow,parity_value p hp]

/-- The supplied quotients determine all remainders. Every accepted step proves
a polynomial identity and uses its actual degree bounds; an incomplete trace fails. -/
def traceValue (p : ℕ) (f g : List ℕ) : List (List ℕ) → Option ℕ
  | [] => if g.length ≤ 1 then some ((g.getD 0 0)^(bound f)%p) else none
  | u::us =>
    let r := remainderVector p f g u
    if bound u+bound g ≤ bound f ∧ bound r ≤ bound f then
      (traceValue p g r us).map (extendValue p (bound f) (bound g) (bound r) (g.getD (bound g) 0))
    else none

theorem trace_value {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (hp : 0 < p)
    (f g : List ℕ) (qs : List (List ℕ)) {v : ℕ} (ok : traceValue p f g qs = some v) :
    (poly (R := K) f).resultant (poly g) (bound f) (bound g) = (v:K) := by
  induction qs generalizing f g v with
  | nil =>
    simp only [traceValue] at ok
    split_ifs at ok with h
    · cases ok
      have hn : bound g = 0 := by unfold bound; omega
      have hc : poly (R := K) g = C (g.getD 0 0 : K) := by
        ext n
        rw [poly_coeff,coeff_C]
        cases n with
        | zero => simp
        | succ n =>
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show g.length ≤ n+1 by omega)]
      rw [hc,hn,resultant_C_zero_right,←CharP.cast_eq_mod K p,Nat.cast_pow]
  | cons u qs ih =>
    simp only [traceValue] at ok
    split_ifs at ok with h
    · obtain ⟨z,hz,hv⟩ := Option.map_eq_some_iff.mp ok
      subst v
      rw [extend_value (K := K) p hp, ←ih _ _ hz]
      have step := remainder_step (remainder_value (K := K) p hp f g u)
        (m := bound f) (n := bound g) (e := bound (remainderVector p f g u))
        (Nat.le_trans (Nat.add_le_add_right (poly_bound u) _) h.1) (poly_bound g)
        (poly_bound _) h.2
      simpa only [poly_coeff] using step

#print axioms trace_value
#print axioms poly_coeff
end Erdos478.DiscriminantCharacters
