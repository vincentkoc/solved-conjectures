import CunninghamJonesGenericFibre
import CunninghamJonesFormalBranches

/-! Embed the rational parameter at a branch value using the formal variable as uniformizer. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
open scoped RatFunc
noncomputable section
variable {K : Type*} [Field K]

abbrev seriesField (K : Type*) [Field K] := FractionRing (PowerSeries K)

def shiftedSeriesPolynomial (b : K) : K[X] →+* seriesField K :=
  (algebraMap (PowerSeries K) (seriesField K)).comp
    (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorEquiv b).toRingHom)

theorem shiftedSeriesPolynomial_injective (b : K) :
    Function.Injective (shiftedSeriesPolynomial b) :=
  (IsFractionRing.injective (PowerSeries K) (seriesField K)).comp
    ((Polynomial.coe_injective K).comp (Polynomial.taylorEquiv b).injective)

def shiftParameter (b : K) : RatFunc K →+* seriesField K :=
  RatFunc.liftRingHom (shiftedSeriesPolynomial b)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (shiftedSeriesPolynomial_injective b))

theorem shiftParameter_poly (b : K) (v : K[X]) :
    shiftParameter b (parameter v)=shiftedSeriesPolynomial b v :=
  RatFunc.liftRingHom_algebraMap ..

theorem shiftParameter_X (b : K) :
    shiftParameter b RatFunc.X = algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C b+PowerSeries.X) := by
  rw [←RatFunc.algebraMap_X,shiftParameter_poly]
  change (algebraMap (PowerSeries K) (seriesField K)) ((taylor b X : K[X]) : PowerSeries K)=_
  rw [taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,add_comm]

theorem shiftParameter_C (b c : K) :
    shiftParameter b (RatFunc.C c)=algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C c) := by
  rw [←RatFunc.algebraMap_C,shiftParameter_poly]
  change (algebraMap (PowerSeries K) (seriesField K)) ((taylor b (C c) : K[X]) : PowerSeries K)=_
  rw [taylor_C,Polynomial.coe_C]

def branchHom (p : K[X]) (hd : 0<p.natDegree) (b : K) : baseField p →+* seriesField K :=
  (shiftParameter b).comp
    (RatFunc.algEquivOfTranscendental (parameter p) ((parameter p).transcendental_of_ne_C (parameter_nonconstant hd))).symm.toRingHom

theorem branchHom_genericFibre (p : K[X]) (hd : 0<p.natDegree) (b : K) :
    (genericFibre p).map (branchHom p hd b) =
      (localFibre p b).map (algebraMap (PowerSeries K) (seriesField K)) := by
  let e := RatFunc.algEquivOfTranscendental (parameter p)
    ((parameter p).transcendental_of_ne_C (parameter_nonconstant hd))
  have gen : e.symm (AdjoinSimple.gen K (parameter p))=RatFunc.X :=
    e.symm_apply_eq.mpr (Subtype.ext (RatFunc.algEquivOfTranscendental_X ..).symm)
  have scal : (branchHom p hd b).comp (algebraMap K (baseField p))=
      (algebraMap (PowerSeries K) (seriesField K)).comp PowerSeries.C := by
    ext c
    exact (congrArg (shiftParameter b) (e.symm.commutes c)).trans (shiftParameter_C b c)
  simp only [genericFibre,localFibre,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,scal]
  change _-C (shiftParameter b (e.symm (AdjoinSimple.gen K (parameter p))))=_
  rw [gen,shiftParameter_X]

#print axioms branchHom_genericFibre
end
end CunninghamChain.JonesMonodromy
