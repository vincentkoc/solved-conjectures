import SierpinskiPrimeShiftHits
import CunninghamPrimeResidueVariance
import CunninghamPrimeDeficitUnion
import CunninghamPrivateFactorMass

/-! # A finite prime-sample variance bound for the residual shifts -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset CunninghamChain.PrivateFactors ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def shortfalls (X : ℕ) (S I : Finset ℕ) (v : ℝ) :=
  X.primesLE.filter fun p ↦ ∃ t ∈ I, ((hits S p t).card:ℝ)<v

/-- The same bound applies to one shift or to a finite set of shifts. -/
theorem finite_shortfall (X Y : ℕ) (S I : Finset ℕ) (δ : ℝ) (pos : 0 < δ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≤ Y)
    (cop : ∀ t ∈ I, ∀ q ∈ S, t.Coprime q) :
    ((shortfalls X S I (mass S-δ)).card:ℝ)*δ^2 ≤
      I.card*(X.primeCounting*mass S+(3+2*mass S)*∑ k ∈ Icc 1 (Y*Y),E X k) := by
  classical
  apply deficit_union_bound X.primesLE I (fun p t ↦ ((hits S p t).card:ℝ)) _ _ _ pos
  intro t ht
  let a (q : ℕ) : ZMod q := -(t:ZMod q)
  have unit (q : ℕ) (hq : q ∈ S) : IsUnit (a q) := ((ZMod.isUnit_iff_coprime t q).mpr (cop t ht q hq)).neg
  have hit (p q : ℕ) : (p:ZMod q)=a q ↔ q ∣ p+t := by
    change (p:ZMod q)= -(t:ZMod q) ↔ _
    rw [←add_eq_zero_iff_eq_neg,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  have count (p : ℕ) : (∑ q ∈ S, indicator (fun (n k : ℕ) ↦ (n:ZMod k)=a k) p q)=
      ((hits S p t).card:ℝ) := by
    simp [indicator,hit,hits,sum_boole]
  simpa only [count,mass] using residue_variance X Y S
    (fun q h ↦ (prime q h).1) (fun q h ↦ (prime q h).2) a unit

/-- Once the aggregate discrepancy is at most π(X), the relative shortfall
is bounded by a constant divided by the reciprocal mass. -/
theorem relative_shortfall {X Y : ℕ} (S I : Finset ℕ) {θ : ℝ} (tp : 0 < θ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≤ Y) (cop : ∀ t ∈ I, ∀ q ∈ S, t.Coprime q)
    (one : 1 ≤ mass S) (err : ∑ k ∈ Icc 1 (Y*Y), E X k ≤ X.primeCounting) :
    ((shortfalls X S I (mass S-θ*mass S)).card:ℝ)*mass S ≤
      (6*I.card/θ^2)*X.primeCounting := by
  have mp : 0 < mass S := by linarith
  have raw := finite_shortfall X Y S I (θ*mass S) (mul_pos tp mp) prime cop
  have mid : (X.primeCounting*mass S+(3+2*mass S)*∑ k ∈ Icc 1 (Y*Y), E X k) ≤
      6*X.primeCounting*mass S := by
    have mono := mul_le_mul_of_nonneg_left err (show 0 ≤ 3+2*mass S by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X.primeCounting) (sub_nonneg.mpr one)]
  have le := raw.trans (mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg I.card))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos tp)]
  apply le_of_mul_le_mul_right _ mp
  nlinarith only [le]

end
end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.finite_shortfall
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.relative_shortfall
