import HosoyaPrimeRootContent
import Erdos478RegularGapPrimes

/-! The product of the derivative resultant and constant coefficient
gives an explicit exceptional modulus for a separable monic polynomial. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial Erdos478.LocalWitness
noncomputable section

def badModulus (f : ℤ[X]) : ℕ := (f.resultant f.derivative).natAbs * (f.eval 0).natAbs

theorem badModulus_pos {f : ℤ[X]} (sf : (f.map (Int.castRingHom ℚ)).Separable) (c : f.eval 0 ≠ 0) :
    0 < badModulus f := Nat.mul_pos (Int.natAbs_pos.mpr (resultant_ne sf)) (Int.natAbs_pos.mpr c)

theorem badModulus_bezout {f : ℤ[X]} (hd : 0 < f.natDegree) : BezoutValue f (badModulus f:ℤ) := by
  obtain ⟨A,B,bez⟩ := resultant_bezout f hd
  have div : f.resultant f.derivative ∣ (badModulus f:ℤ) :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast,badModulus] using
      (Nat.dvd_mul_right (f.resultant f.derivative).natAbs (f.eval 0).natAbs))
  obtain ⟨c,hc⟩ := div
  refine ⟨A*C c,B*C c,?_⟩
  rw [hc,C_mul,← bez]
  ring

theorem lift_regular_residue {f : ℤ[X]} {p : ℕ} (pr : p.Prime) (good : ¬p ∣ badModulus f)
    (root : ∃ x : ZMod p, f.eval₂ (Int.castRingHom _) x=0) : UnitRoot f p := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨x,hx⟩ := root
  have nz : x ≠ 0 := by
    rintro rfl
    have hc : ((f.eval 0:ℤ):ZMod p)=0 := by
      have eq := eval₂_at_intCast (p:=f) (Int.castRingHom (ZMod p)) 0
      simpa using eq.symm.trans (by simpa using hx)
    exact good (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)) _)
  have notdiv : ¬p ∣ x.val := fun dv => nz ((ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr dv))
  refine ⟨x.val,(pr.coprime_iff_not_dvd.mpr notdiv).symm.isCoprime,?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have eq := eval₂_at_intCast (p:=f) (Int.castRingHom (ZMod p)) (x.val:ℤ)
  exact eq.symm.trans (by simpa using hx)

#print axioms badModulus_bezout
#print axioms lift_regular_residue
end
end Arxiv.«2211.10788».PrimeFibre
