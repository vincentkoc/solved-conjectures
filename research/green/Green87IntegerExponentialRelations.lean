import Green87IntegralExponentialApproximation

/-! The integer arguments in a relation among exponentials make every
approximating polynomial value an integer, including its residue modulo the prime. -/

namespace Green87IntegerExponentialRelations

open Filter Finset Green87IntegralExponentialApproximation
open scoped Nat

theorem unit_lower {z : ℤ} (hz : z≠0) : (1:ℝ) ≤ ‖(z:ℂ)‖ := by
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hz; omega)

theorem residue_nonzero {b n : ℤ} {p : ℕ} (pp : p.Prime) (hb : b≠0)
    (large : b.natAbs < p) (notDiv : ¬(p:ℤ)∣n) (m : ℤ) : b*n + p*m ≠ 0 := by
  let : Fact p.Prime := ⟨pp⟩
  have bn : (b:ZMod p)≠0 := by
    intro eq
    have dv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq)
    rw [Int.natAbs_natCast] at dv
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hb) large dv
  have nn : (n:ZMod p)≠0 := fun eq => notDiv ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq)
  intro eq
  have cast := congrArg (fun x : ℤ => (x:ZMod p)) eq
  exact mul_ne_zero bn nn (by simpa using cast)

theorem no_relation (S : Finset ℕ) (pos : ∀ i∈S, 0 < i) (b : ℤ) (hb : b≠0) (a : ℕ → ℤ) :
    (b:ℂ)+∑ i∈S, (a i:ℂ)*Complex.exp (i:ℂ) ≠ 0 := by
  intro relation
  let A := ∑ i∈S, ‖(a i:ℂ)‖
  obtain ⟨c,B,approx⟩ := approximate S pos
  have eventuallySmall := (decays A c).eventually_lt_const (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,small⟩ := eventually_atTop.mp eventuallySmall
  obtain ⟨p,large,pp⟩ := Nat.exists_infinite_primes (max N (max B b.natAbs)+2)
  obtain ⟨n,hn,z,err⟩ := approx p (by omega) pp
  let m := ∑ i∈S, a i*z i
  let v : ℤ := b*n+p*m
  have nonzero : v≠0 := residue_nonzero pp hb (by omega) hn m
  let u (i : ℕ) := (n:ℂ)*Complex.exp (i:ℂ)-(p:ℂ)*(z i:ℂ)
  have sumEq : ∑ i∈S, (a i:ℂ)*u i = -(v:ℂ) := by
    have each (i : ℕ) : (a i:ℂ)*u i =
        (n:ℂ)*((a i:ℂ)*Complex.exp (i:ℂ)) - (p:ℂ)*((a i:ℂ)*(z i:ℂ)) := by dsimp [u]; ring
    simp only [each,sum_sub_distrib,←mul_sum]
    have sr : (∑ i∈S, (a i:ℂ)*Complex.exp (i:ℂ))= -(b:ℂ) := by linear_combination relation
    rw [sr]; dsimp [v,m]; push_cast; ring
  have estimate : ‖(v:ℂ)‖ ≤ A*(c^p/((p-1).factorial:ℝ)) := by
    calc
      ‖(v:ℂ)‖ = ‖∑ i∈S, (a i:ℂ)*u i‖ := by rw [sumEq,norm_neg]
      _ ≤ ∑ i∈S, ‖(a i:ℂ)*u i‖ := norm_sum_le ..
      _ ≤ ∑ i∈S, ‖(a i:ℂ)‖*(c^p/((p-1).factorial:ℝ)) := by
        apply sum_le_sum; intro i hi
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (err i hi) (norm_nonneg _)
      _ = _ := (sum_mul ..).symm
  have tiny := small (p-1) (by omega)
  rw [show p-1+1=p by omega] at tiny
  rw [←mul_div_assoc] at estimate
  exact (not_lt_of_ge (unit_lower nonzero)) (estimate.trans_lt tiny)

end Green87IntegerExponentialRelations

#print axioms Green87IntegerExponentialRelations.unit_lower
#print axioms Green87IntegerExponentialRelations.residue_nonzero
#print axioms Green87IntegerExponentialRelations.no_relation
