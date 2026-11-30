import CunninghamJonesUniformizerRadical
import CunninghamJonesUnramifiedFibre

/-! Irreducibility of a parameter radical over the whole geometric splitting field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
noncomputable section
variable {K : Type*} [Field K]

def scaledParameter (p : K[X]) (b c : K) : baseField p :=
  algebraMap K _ c * (AdjoinSimple.gen K (parameter p)-algebraMap K _ b)

theorem branch_scaledParameter {p : K[X]} (hd : 0<p.natDegree) (b c : K) :
    branchHom p hd b (scaledParameter p b c)=
      algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C c*PowerSeries.X) := by
  let e := RatFunc.algEquivOfTranscendental (parameter p)
    ((parameter p).transcendental_of_ne_C (parameter_nonconstant hd))
  have scal (v : K) : branchHom p hd b (algebraMap K _ v)=
      algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C v) :=
    (congrArg (shiftParameter b) (e.symm.commutes v)).trans (shiftParameter_C b v)
  have gen : e.symm (AdjoinSimple.gen K (parameter p))=RatFunc.X :=
    RatFunc.algEquivOfTranscendental_symm_gen ..
  have atGen : branchHom p hd b (AdjoinSimple.gen K (parameter p))=
      algebraMap (PowerSeries K) (seriesField K) (PowerSeries.C b+PowerSeries.X) :=
    (congrArg (shiftParameter b) gen).trans (shiftParameter_X b)
  simp [scaledParameter,scal,atGen]

theorem regular_radical_full_degree [IsAlgClosed K] {p : K[X]} (hm : p.Monic)
    (hd : 0<p.natDegree) {b c : K} (sep : (p-C b).Separable) (hc : c≠0)
    {d : ℕ} (pos : 0<d) :
    Irreducible ((X : (genericFibre p).SplittingField[X])^d -
      C (algebraMap (baseField p) (genericFibre p).SplittingField (scaledParameter p b c))) := by
  obtain ⟨j,comm⟩ := regular_splitting_embedding hm hd sep
  have eq := RingHom.congr_fun comm (scaledParameter p b c)
  change j (algebraMap _ _ _) = _ at eq
  apply (monic_X_pow_sub_C _ pos.ne').irreducible_of_irreducible_map j
  simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,eq,
    branch_scaledParameter] using (uniformizer_radical_irreducible (d:=d) hc pos)

#print axioms branch_scaledParameter
#print axioms regular_radical_full_degree
end
end CunninghamChain.JonesMonodromy
