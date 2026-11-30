import CunninghamJonesParameterCompletion
import CunninghamJonesRegularSheets
import CunninghamJonesUnsplitBranch
import CunninghamJonesLocalTranspositions

/-! Specializing the generic parameter at one simple branch yields a transposition. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
open scoped RatFunc Classical
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem local_regular_roots {p : K[X]} (hm : p.Monic) (hd : 0<p.natDegree) {c : K}
    (simple : p.derivative.derivative.eval c≠0)
    (isolate : ∀ x, p.eval x=p.eval c → p.derivative.eval x=0 → x=c) :
    ∃ U : Finset (seriesField K), p.natDegree≤U.card+2 ∧ ∀ x∈U,
      ((localFibre p (p.eval c)).map (algebraMap (PowerSeries K) (seriesField K))).eval x=0 := by
  classical
  obtain ⟨S,sz,hS⟩ := regular_sheets hd simple isolate
  have lift (x : S) := simple_lift hm hd (hS x x.2).1 (hS x x.2).2
  let j := algebraMap (PowerSeries K) (seriesField K)
  let i : S ↪ seriesField K := ⟨fun x => j (lift x).choose,by
    intro x y h
    apply Subtype.ext
    rw [←(lift x).choose_spec.2,←(lift y).choose_spec.2]
    exact congrArg _ (IsFractionRing.injective (PowerSeries K) (seriesField K) h)⟩
  refine ⟨Finset.univ.map i,by simpa using sz,?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  change ((localFibre p (p.eval c)).map j).eval (j (lift y).choose)=0
  rw [eval_map_apply,(lift y).choose_spec.1,map_zero]

theorem generic_transposition {p : K[X]} (hm : p.Monic) (hd : 0<p.natDegree)
    (sep : (genericFibre p).Separable) {c : K} (crit : p.derivative.eval c=0)
    (simple : p.derivative.derivative.eval c≠0)
    (isolate : ∀ x, p.eval x=p.eval c → p.derivative.eval x=0 → x=c) :
    let f := genericFibre p
    ∃ g : f.Gal, (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) g).IsSwap := by
  let : Algebra (baseField p) (seriesField K) := (branchHom p hd (p.eval c)).toAlgebra
  have eq : (genericFibre p).map (algebraMap (baseField p) (seriesField K))=
      (localFibre p (p.eval c)).map (algebraMap (PowerSeries K) (seriesField K)) :=
    branchHom_genericFibre p hd (p.eval c)
  obtain ⟨U,sz,hU⟩ := local_regular_roots hm hd simple isolate
  refine transposition_of_local_roots sep (genericFibre_shape hm hd).1.ne_zero
    (D:=seriesField K) (by rw [eq];exact localFibre_nonsplit hm hd crit) U ?_ ?_
  · intro x hx
    rw [←eval_map_algebraMap,eq]
    exact hU x hx
  · rwa [(genericFibre_shape hm hd).2]

#print axioms generic_transposition
end
end CunninghamChain.JonesMonodromy
