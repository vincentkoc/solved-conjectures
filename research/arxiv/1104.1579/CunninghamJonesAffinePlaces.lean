import CunninghamJonesUnramifiedFibre

/-! Complete an affine parameter at a prescribed value and with a prescribed nonzero slope. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section
variable {K : Type*} [Field K]

def affineSeriesPoly (a h : K) : K[X] →+* seriesField K :=
  (algebraMap (PowerSeries K) (seriesField K)).comp ((PowerSeries.rescale h).comp
    (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorEquiv a).toRingHom))

def affinePlace (a h : K) (nh : h≠0) : RatFunc K →+* seriesField K :=
  RatFunc.liftRingHom (affineSeriesPoly a h)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ((IsFractionRing.injective _ _).comp
      ((PowerSeries.rescale_injective nh).comp ((Polynomial.coe_injective K).comp (Polynomial.taylorEquiv a).injective))))

theorem rescale_const (h c : K) : PowerSeries.rescale h (PowerSeries.C c)=PowerSeries.C c := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C]

theorem affinePlace_poly (a h : K) (nh : h≠0) (v : K[X]) :
    affinePlace a h nh (parameter v)=affineSeriesPoly a h v := RatFunc.liftRingHom_algebraMap ..

theorem affinePlace_X (a h : K) (nh : h≠0) : affinePlace a h nh RatFunc.X=
    algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C a+PowerSeries.C h*PowerSeries.X) := by
  rw [←RatFunc.algebraMap_X,affinePlace_poly]
  change (algebraMap (PowerSeries K) (seriesField K)) (PowerSeries.rescale h ((taylor a X : K[X]) : PowerSeries K))=_
  rw [taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,map_add,rescale_const,PowerSeries.rescale_X,add_comm]

theorem affinePlace_C (a h : K) (nh : h≠0) (c : K) : affinePlace a h nh (RatFunc.C c)=
    algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C c) := by
  rw [←RatFunc.algebraMap_C,affinePlace_poly]
  change (algebraMap (PowerSeries K) (seriesField K)) (PowerSeries.rescale h ((taylor a (C c) : K[X]) : PowerSeries K))=_
  rw [taylor_C,Polynomial.coe_C,rescale_const]

def pencil (p : K[X]) (b s : K) : (RatFunc K)[X] :=
  p.map (RatFunc.C : K →+* RatFunc K)-C (RatFunc.C b+RatFunc.C s*RatFunc.X)

def scaledLocal (p : K[X]) (c v : K) : (PowerSeries K)[X] :=
  p.map PowerSeries.C-C (PowerSeries.C c+PowerSeries.C v*PowerSeries.X)

theorem rescale_local (p : K[X]) (c v : K) :
    (localFibre p c).map (PowerSeries.rescale v)=scaledLocal p c v := by
  have k : (PowerSeries.rescale v).comp PowerSeries.C=PowerSeries.C := RingHom.ext (rescale_const v)
  have val : PowerSeries.rescale v (PowerSeries.C c+PowerSeries.X)=PowerSeries.C c+PowerSeries.C v*PowerSeries.X := by
    rw [map_add,rescale_const,PowerSeries.rescale_X]
  simp only [localFibre,scaledLocal,Polynomial.map_sub,Polynomial.map_map,k,Polynomial.map_C,val]

theorem pencil_at_place (p : K[X]) (b s a h : K) (nh : h≠0) :
    (pencil p b s).map (affinePlace a h nh)=
      (scaledLocal p (b+s*a) (s*h)).map (algebraMap (PowerSeries K) (seriesField K)) := by
  let e := algebraMap (PowerSeries K) (seriesField K)
  have k : (affinePlace a h nh).comp RatFunc.C=e.comp PowerSeries.C := RingHom.ext (affinePlace_C a h nh)
  have val : affinePlace a h nh (RatFunc.C b+RatFunc.C s*RatFunc.X)=
      e (PowerSeries.C (b+s*a)+PowerSeries.C (s*h)*PowerSeries.X) := by
    simp only [map_add,map_mul,affinePlace_X,affinePlace_C,e]
    ring
  simp only [pencil,scaledLocal,Polynomial.map_sub,Polynomial.map_map,k,Polynomial.map_C,val,e]

#print axioms pencil_at_place
#print axioms rescale_local
end
end CunninghamChain.JonesJointFields
