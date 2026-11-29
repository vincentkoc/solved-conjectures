import LucasFibonacciAffineGCD
import LucasFibonacciToralGaps

/-! At a zero of either Hosoya value, a signed power of the Fibonacci unit
represents the same element modulo scalar units. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open QuadraticAlgebra

def rootUnit (R : Type*) [CommRing R] : (FibAlg R)ˣ :=
  ⟨ω,ω-1,by linear_combination fib_root_sq (R:=R),by linear_combination fib_root_sq (R:=R)⟩

def scalarUnits (R : Type*) [CommRing R] : Rˣ →* (FibAlg R)ˣ :=
  Units.map (algebraMap R (FibAlg R)).toMonoidHom

abbrev Projective (R : Type*) [CommRing R] := (FibAlg R)ˣ ⧸ (scalarUnits R).range

def project (R : Type*) [CommRing R] : (FibAlg R)ˣ →* Projective R :=
  QuotientGroup.mk' (scalarUnits R).range

theorem project_scalar {R : Type*} [CommRing R] (a : Rˣ) :
    project R (scalarUnits R a)=1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

private theorem conjugate_lower (R : Type*) [CommRing R] (n : ℕ) :
    (1-(ω:FibAlg R))^(n+2) = -(Nat.fib (n+2):FibAlg R)*(ω-4) -
      (HosoyaNeighbor.lower.value n:FibAlg R) := by
  have sq : (1-(ω:FibAlg R))^2=(1-ω)+1 := by linear_combination fib_root_sq (R:=R)
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show Nat.fib (0+2)=1 by decide,show HosoyaNeighbor.lower.value 0=2 by decide]
    change (1-(ω:FibAlg R))^2=_
    rw [sq];push_cast;ring
  | one =>
    rw [show Nat.fib (1+2)=2 by decide,show HosoyaNeighbor.lower.value 1=5 by decide]
    change (1-(ω:FibAlg R))^3=_
    rw [pow_succ,sq];push_cast;linear_combination fib_root_sq (R:=R)
  | more n a b =>
    rw [pow_add _ (n+2) 2,sq,mul_add,mul_one,←pow_succ,b,a,Nat.fib_add_two (n:=n+2),
      HosoyaNeighbor.value_step]
    push_cast;ring

def signedIndex (s : HosoyaNeighbor) (i : ℕ) : ℤ :=
  match s with | .upper => i | .lower => -(i:ℤ)

private theorem power_at_hit {q : ℕ} (s : HosoyaNeighbor) (n : ℕ) (hit : q∣s.value n) :
    ∃ c : ZMod q, ((rootUnit (ZMod q))^(signedIndex s (n+2)) : (FibAlg (ZMod q))ˣ).val =
      algebraMap (ZMod q) (FibAlg (ZMod q)) c*(ω-4) := by
  have hz := congrArg (algebraMap (ZMod q) (FibAlg (ZMod q))) ((ZMod.natCast_eq_zero_iff ..).mpr hit)
  simp only [map_natCast,map_zero] at hz
  cases s with
  | upper =>
    refine ⟨Nat.fib (n+2),?_⟩
    change (lucasFibonacciSum (n+2):FibAlg (ZMod q))=0 at hz
    simp only [signedIndex,zpow_natCast,Units.val_pow_eq_pow_val,map_natCast]
    change (ω:FibAlg (ZMod q))^(n+2)=_
    simpa only [hz,add_zero] using upper_power (ZMod q) (n+2)
  | lower =>
    refine ⟨(-1:ZMod q)^(n+2)*(-(Nat.fib (n+2):ZMod q)),?_⟩
    simp only [signedIndex,zpow_neg,zpow_natCast,←inv_pow,Units.val_pow_eq_pow_val,
      map_mul,map_pow,map_neg,map_one,map_natCast]
    change ((ω:FibAlg (ZMod q))-1)^(n+2)=_
    rw [show (ω:FibAlg (ZMod q))-1 = (-1)*(1-ω) by ring,mul_pow,conjugate_lower,hz]
    ring

/-- A common zero identifies the signed powers with the class of ω−4. -/
theorem project_at_hit {q : ℕ} (s : HosoyaNeighbor) (n : ℕ) (hit : q∣s.value n) :
    ∃ d : (FibAlg (ZMod q))ˣ,d.val=ω-4 ∧
      project (ZMod q) (rootUnit (ZMod q))^(signedIndex s (n+2))=project (ZMod q) d := by
  obtain ⟨c,hc⟩ := power_at_hit s n hit
  let X := rootUnit (ZMod q) ^ signedIndex s (n+2)
  have prod : IsUnit (algebraMap (ZMod q) (FibAlg (ZMod q)) c*(ω-4)) := hc ▸ X.isUnit
  have hc' := isUnit_of_mul_isUnit_left prod
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hc'
  have cu : IsUnit c := IsUnit.of_mul_eq_one z.re (by simpa using congrArg QuadraticAlgebra.re hz)
  let d := (isUnit_of_mul_isUnit_right prod).unit
  have e : X=scalarUnits _ cu.unit*d := by
    apply Units.ext
    simpa [scalarUnits,d] using hc
  refine ⟨d,IsUnit.unit_spec _,?_⟩
  rw [←map_zpow (project (ZMod q)) (rootUnit (ZMod q)) (signedIndex s (n+2))]
  change project (ZMod q) X=_
  rw [e,map_mul,project_scalar]
  exact one_mul (project (ZMod q) d)

#print axioms project_at_hit
end Arxiv.«2211.10788».HosoyaAffineAlgebra
