import CunninghamJonesFormalBranches

/-! A critical value gives a nonsplit deformation over the Laurent series field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem localFibre_nonsplit {p : K[X]} (hm : p.Monic) (hd : 0<p.natDegree) {c : K}
    (crit : p.derivative.eval c=0) :
    ¬((localFibre p (p.eval c)).map (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))).Splits := by
  let R := PowerSeries K
  let L := FractionRing R
  let j := algebraMap R L
  let f := localFibre p (p.eval c)
  have mon : f.Monic := localFibre_monic hm hd _
  intro h
  have split : f.Splits := by
    apply Splits.of_splits_map_of_injective (IsFractionRing.injective R L) h
    intro x hx
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine ⟨f,mon,?_⟩
    exact (eval_map_algebraMap ..).symm.trans ((mem_roots (mon.map j).ne_zero).mp hx)
  let π := PowerSeries.constantCoeff (R:=K)
  have mp : f.map π=p-C (p.eval c) := reduce_localFibre ..
  have fp : f.map π ≠0 := (mon.map π).ne_zero
  have hc : c∈(f.map π).roots := by
    apply (mem_roots fp).mpr
    simp [mp,IsRoot]
  rw [split.roots_map_of_ne_zero fp] at hc
  obtain ⟨z,hz,eq⟩ := Multiset.mem_map.mp hc
  exact no_critical_lift crit eq ((mem_roots mon.ne_zero).mp hz)

#print axioms localFibre_nonsplit
end
end CunninghamChain.JonesMonodromy
