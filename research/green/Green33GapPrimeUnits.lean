import Green33PolynomialDenominatorGrid
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Fixed exceptional primes can be discarded before reading the two
signs of a bounded-deficit group order. -/
namespace Green33PolynomialRigidity
open Polynomial

theorem positive_grid (F:ℚ[X]) :
    ∃ d:ℕ,0<d ∧ ∃ P:ℤ[X],P.natDegree=F.natDegree ∧
      ∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ) := by
  obtain ⟨v,non,P,deg,grid⟩:=denominator_grid F
  refine ⟨v.natAbs,Int.natAbs_pos.mpr non,?_⟩
  rcases le_or_gt 0 v with pos|neg
  · refine ⟨P,deg,?_⟩
    have eq:(v.natAbs:ℤ)=v:=Int.natAbs_of_nonneg pos
    have q:(v.natAbs:ℚ)=(v:ℚ):=by rw [←Int.cast_natCast (R:=ℚ) v.natAbs,eq]
    simpa only [q] using grid
  · refine ⟨-P,(natDegree_neg _).trans deg,fun n=>?_⟩
    have eq:(v.natAbs:ℤ)= -v:=Int.ofNat_natAbs_of_nonpos neg.le
    have q:(v.natAbs:ℚ)= -(v:ℚ):=by rw [←Int.cast_natCast (R:=ℚ) v.natAbs,eq,Int.cast_neg]
    rw [eval_neg,Int.cast_neg,q,grid];ring

theorem large_not_dvd {z:ℤ} (zn:z≠0) {p:ℕ} (high:z.natAbs<p) : ¬(p:ℤ)∣z := by
  intro dv
  have d:p∣z.natAbs:=Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr dv)
  exact high.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr zn) d)

def primeCutoff (d j:ℕ):ℕ:=max 2 (max d (4*(j:ℤ)-9).natAbs)

theorem gap_coprime {d j k q p:ℕ} (dp:0<d) (high:primeCutoff d j<p) (prime:p.Prime)
    (gap:k^2+2=2*q+j) (div:p∣q) : (d*(2*k+1)).Coprime p := by
  have hd:d<p:=(le_trans (le_max_left ..) (le_max_right ..)).trans_lt high
  have ex:(4*(j:ℤ)-9).natAbs<p:=(le_trans (le_max_right ..) (le_max_right ..)).trans_lt high
  apply Nat.Coprime.mul_left
  · apply Nat.Coprime.symm
    exact prime.coprime_iff_not_dvd.mpr (fun dv=>hd.not_ge (Nat.le_of_dvd dp dv))
  apply Nat.Coprime.symm
  apply prime.coprime_iff_not_dvd.mpr
  intro bad
  have unit:¬(p:ℤ)∣4*(j:ℤ)-9:=large_not_dvd (by omega) ex
  apply unit
  have cover:(k:ℤ)^2+2=2*q+j:=by exact_mod_cast gap
  have d1:(p:ℤ)∣2*(k:ℤ)+1:=by exact_mod_cast bad
  have d2:(p:ℤ)∣(q:ℤ):=by exact_mod_cast div
  have eq:4*(j:ℤ)-9=(2*k+1)*(2*(k:ℤ)-1)-8*q:=by linear_combination -4*cover
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_right d2 _)

#print axioms positive_grid
#print axioms gap_coprime
end Green33PolynomialRigidity
