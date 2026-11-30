import Mathlib

/-! Simple roots lift over a formal parameter and critical roots cannot lift to a single power series. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial PowerSeries
noncomputable section
variable {K : Type*} [Field K]

def localFibre (p : K[X]) (b : K) : (PowerSeries K)[X] :=
  p.map PowerSeries.C - Polynomial.C (PowerSeries.C b + PowerSeries.X)

theorem localFibre_monic {p : K[X]} (hm : p.Monic) (hd : 0<p.natDegree) (b : K) :
    (localFibre p b).Monic := by
  apply (hm.map _).sub_of_left
  exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rwa [hm.natDegree_map]))

theorem reduce_localFibre (p : K[X]) (b : K) :
    (localFibre p b).map PowerSeries.constantCoeff=p-Polynomial.C b := by
  simp [localFibre,Polynomial.map_map]

theorem first_coefficient (p : K[X]) (z : PowerSeries K) :
    PowerSeries.coeff 1 ((p.map PowerSeries.C).eval z) =
      PowerSeries.coeff 1 z*p.derivative.eval (PowerSeries.constantCoeff z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,eval_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    simp [derivative_mul,derivative_X_pow,PowerSeries.coeff_one_pow]
    ring

theorem no_critical_lift {p : K[X]} {c : K} (crit : p.derivative.eval c=0)
    {z : PowerSeries K} (hz : PowerSeries.constantCoeff z=c) :
    ¬(localFibre p (p.eval c)).IsRoot z := by
  intro h
  have eq : (p.map PowerSeries.C).eval z=PowerSeries.C (p.eval c)+PowerSeries.X :=
    sub_eq_zero.mp (by simpa [localFibre,IsRoot] using h)
  have e := congrArg (PowerSeries.coeff 1) eq
  simp [first_coefficient,hz,crit] at e

theorem simple_lift {p : K[X]} (hm : p.Monic) (hd : 0<p.natDegree) {b a : K}
    (ha : p.eval a=b) (reg : p.derivative.eval a≠0) :
    ∃ z : PowerSeries K, (localFibre p b).IsRoot z ∧ PowerSeries.constantCoeff z=a := by
  let I := IsLocalRing.maximalIdeal (PowerSeries K)
  let : IsAdicComplete I (PowerSeries K) := by
    dsimp only [I];rw [PowerSeries.maximalIdeal_eq_span_X];infer_instance
  let : HenselianRing (PowerSeries K) I := by infer_instance
  have ker : RingHom.ker (PowerSeries.constantCoeff (R:=K))=I := PowerSeries.ker_coeff_eq_max_ideal
  have init : (localFibre p b).eval (PowerSeries.C a)∈I := by
    rw [←ker,RingHom.mem_ker]
    simp [localFibre,ha]
  have unit : IsUnit ((localFibre p b).derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [localFibre,Polynomial.derivative_map] using isUnit_iff_ne_zero.mpr reg
  obtain ⟨z,hz,he⟩ := HenselianRing.is_henselian (I:=I) _ (localFibre_monic hm hd b) _ init
    (unit.map (Ideal.Quotient.mk I))
  refine ⟨z,hz,?_⟩
  rw [←ker,RingHom.mem_ker] at he
  rw [map_sub,PowerSeries.constantCoeff_C] at he
  exact sub_eq_zero.mp he

#print axioms no_critical_lift
#print axioms simple_lift
end
end CunninghamChain.JonesMonodromy
