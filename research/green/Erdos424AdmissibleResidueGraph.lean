import Erdos424UnitCommutatorOrbits

/-! Bézout converts commutator invariance to translation by six. -/

namespace Erdos424AdmissibleResidueGraph

open Erdos424UnitCommutatorOrbits

theorem bezout_step (m a : ℕ) (g : Nat.gcd a m = 6) :
    (Nat.gcdA a m) • (a : ZMod m) = 6 := by
  have e := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab a m)
  rw [g] at e
  push_cast at e
  simpa [zsmul_eq_mul, mul_comm, ZMod.natCast_self] using e.symm

theorem by_six (m u v : ℕ) [NeZero m] (huv : u ≤ v) (hu : Nat.Coprime m u)
    (hv : Nat.Coprime m v) (g : Nat.gcd (v-u) m = 6) {s : Set (ZMod m)}
    (fu : Set.MapsTo (affine (u : ZMod m)) s s)
    (fv : Set.MapsTo (affine (v : ZMod m)) s s) :
    Set.MapsTo (fun x => x+6) s s := by
  have uunit : IsUnit (u : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hu.symm
  have vunit : IsUnit (v : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hv.symm
  have e := multiple (translate uunit vunit fu fv) (Nat.gcdA (v-u) m)
  have eq := bezout_step m (v-u) g
  rw [Nat.cast_sub huv] at eq
  simpa only [eq] using e

end Erdos424AdmissibleResidueGraph

#print axioms Erdos424AdmissibleResidueGraph.bezout_step
#print axioms Erdos424AdmissibleResidueGraph.by_six
