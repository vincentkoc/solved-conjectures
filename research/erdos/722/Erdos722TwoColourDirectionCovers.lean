import Erdos722AffineColourEdits

/-! # Compressing a scalar direction subspace into planes and optional single directions -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def PlanePass (c : Fibre) (v : Datum d) (B : Block d) := ∀ x∈B.val, slope c v x=0
def VectorPass (v : Datum d) (x : Cube d) := evalAt x v+evalAt 0 v=0

theorem both_bits {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (v : Datum d) (x : Cube d) :
    VectorPass v x ↔ slope c v x=0 ∧ slope e v x=0 := by
  rw [←colour_delta,←colour_delta]
  exact (show ∀ c e : Fibre,c≠0 → e≠0 → c≠e → ∀ w : Fibre,w=0 ↔ dot c w=0 ∧ dot e w=0 by decide +kernel)
    c e hc he ne _

structure Cover (U : Submodule (ZMod 2) (Cube d)) where
  planes : Finset (Block d)
  singles : Finset (Cube d)
  origin : ∀ B∈planes,(0 : Cube d)∈B.val
  nz : ∀ x∈singles,x≠0
  size : planes.card+singles.card≤(Module.finrank (ZMod 2) U+1)/2
  flat : ∀ c v, Flat c U v ↔ (∀ B∈planes,PlanePass c v B) ∧ (∀ x∈singles,slope c v x=0)

theorem exists_cover (U : Submodule (ZMod 2) (Cube d)) : Nonempty (Cover U) := by
  let r := Module.finrank (ZMod 2) U
  by_cases small : r≤1
  · obtain ⟨T,sz,nz,span⟩ := generators U
    refine ⟨⟨∅,T,by simp,fun x hx eq => nz (eq ▸ hx),?_,?_⟩⟩
    · simp only [card_empty,zero_add,sz]
      change r≤(r+1)/2
      omega
    · intro c v
      rw [span_test c v U span]
      simp [Subtype.forall]
  obtain ⟨T,S,span,ok,cap⟩ := basis_plane_cover U (show 2≤r by omega)
  refine ⟨⟨S,∅,fun B h => (ok.1 B h).1,by simp,by simpa using cap,?_⟩⟩
  intro c v
  simp only [notMem_empty,false_implies,forall_const,and_true]
  constructor
  · intro h B hb x hx
    exact (flat_iff ..).mp h ((ok.1 B hb).2 x hx)
  · intro h
    apply (span_test c v U span).2
    intro x
    obtain ⟨B,hb,mem⟩ := ok.2 x x.prop
    exact h B hb x mem

/-- Peel a single shared direction while retaining exact dimension and span. -/
theorem peel (U : Submodule (ZMod 2) (Cube d)) {x : Cube d} (hx : x∈U) (nx : x≠0) :
    ∃ W : Submodule (ZMod 2) (Cube d),Module.finrank (ZMod 2) W+1=Module.finrank (ZMod 2) U ∧
      ∀ c v, Flat c U v ↔ Flat c W v ∧ slope c v x=0 := by
  let y : U := ⟨x,hx⟩
  let L := Submodule.span (ZMod 2) ({y} : Set U)
  obtain ⟨K,comp⟩ := L.exists_isCompl
  let W := K.map U.subtype
  have dl : Module.finrank (ZMod 2) L=1 := finrank_span_singleton (show y≠0 from fun h => nx (congrArg Subtype.val h))
  have dk := Submodule.finrank_add_eq_of_isCompl comp
  have rank : Module.finrank (ZMod 2) K=Module.finrank (ZMod 2) W :=
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective K).finrank_eq
  have line : L.map U.subtype=Submodule.span (ZMod 2) {x} := by simp [L,Submodule.map_span,y]
  have sum : W ⊔ Submodule.span (ZMod 2) {x}=U := by
    rw [←line,show W=K.map U.subtype from rfl,←Submodule.map_sup,comp.symm.sup_eq_top,Submodule.map_top,U.range_subtype]
  refine ⟨W,by omega,fun c v => ?_⟩
  rw [flat_iff,flat_iff,←sum,sup_le_iff,Submodule.span_le,Set.singleton_subset_iff]
  rfl

#print axioms peel
#print axioms exists_cover
end
end Erdos722.DiagonalPeriods
