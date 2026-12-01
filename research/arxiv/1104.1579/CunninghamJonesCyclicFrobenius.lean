import CunninghamJonesCyclicMultiplierLift

/-! Exponent multiplication and coefficient reduction in the cyclic group ring. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra

abbrev Cyc (R : Type*) [Semiring R] (N : ℕ) := AddMonoidAlgebra R (ZMod N)

noncomputable def scale {R : Type*} [CommRing R] {N : ℕ} (t : ZMod N) :
    Cyc R N →+* Cyc R N := mapDomainRingHom R (AddMonoidHom.mulLeft t)

@[simp] theorem scale_single {R : Type*} [CommRing R] {N : ℕ} (t i : ZMod N) (v : R) :
    scale t (single i v) = single (t*i) v := by
  simp [scale, mapDomainRingHom, mapDomain_single]

@[simp] theorem scale_one {R : Type*} [CommRing R] {N : ℕ} (v : Cyc R N) : scale 1 v=v := by
  induction v using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add i c v _ _ ih => simp [ih]

noncomputable def reduce (p : ℕ) {N : ℕ} : Cyc ℤ N →+* Cyc (ZMod p) N :=
  mapRingHom _ (Int.castRingHom _)

theorem reduction_kernel (p : ℕ) {N : ℕ} (v : Cyc ℤ N) (h : reduce p v=0) :
    (p : Cyc ℤ N)∣v := by
  let b : Cyc ℤ N := .ofCoeff (v.coeff.mapRange (· / (p:ℤ)) (Int.zero_ediv _))
  refine ⟨b, ?_⟩
  rw [←nsmul_eq_mul]
  ext i
  have e := congrArg (fun u : Cyc (ZMod p) N => u.coeff i) h
  have d : (p:ℤ)∣v.coeff i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    simpa [reduce,AddMonoidAlgebra.coeff_mapRingHom] using e)
  change v.coeff i=(p:ℤ)*(v.coeff i / p)
  exact (Int.mul_ediv_cancel' d).symm

theorem reduce_scale (p : ℕ) {N : ℕ} (t : ZMod N) (v : Cyc ℤ N) :
    reduce p (scale t v)=scale t (reduce p v) := by
  induction v using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add i c v _ _ ih => simp [reduce,mapRingHom_single,ih,scale_single] at *

theorem frobenius_scale (p : ℕ) [Fact p.Prime] {N : ℕ} (n : ℕ) (v : Cyc (ZMod p) N) :
    scale ((p:ZMod N)^n) v=v^(p^n) := by
  let : CharP (Cyc (ZMod p) N) p := (CharP.charP_iff_prime_eq_zero (Fact.out : Nat.Prime p)).mpr (by
    ext i
    simp [AddMonoidAlgebra.coeff_natCast])
  induction v using AddMonoidAlgebra.induction with
  | zero => simp [Nat.Prime.ne_zero (Fact.out : Nat.Prime p)]
  | single_add i c v _ _ ih =>
    rw [map_add,add_pow_char_pow,ih,scale_single,single_pow,ZMod.pow_card_pow]
    simp [nsmul_eq_mul]

#print axioms reduction_kernel
#print axioms frobenius_scale
end CunninghamChain.CyclicJones
