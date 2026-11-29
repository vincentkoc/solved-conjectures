import Green51GraphAlternativeRoots
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Two distinct root sizes at every binary ambient dimension at least ten -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51FibreGraphs Green51HyperplaneRoots
open scoped Classical Pointwise

abbrev Tri := ZMod 2 × ZMod 2 × ZMod 2

def fourSites : Finset Tri := {0,(1,0,0),(0,1,0),(0,0,1)}

theorem four_hole : fourSites.card=4 ∧ (0:Tri)∈fourSites ∧ fourSites+fourSites=univ.erase (1,1,1) := by decide

theorem complete_three (n : ℕ) :
    let E := GaloisField 2 3
    ∃ f : ((E×E) × (Fin n → ZMod 2)) → Tri, Complete f := by
  classical
  let E := GaloisField 2 3
  have dim : Module.finrank (ZMod 2) E=Module.finrank (ZMod 2) Tri := by
    rw [GaloisField.finrank 2 (by decide : 3≠0)]
    simp [Tri,Module.finrank_prod]
  let e := LinearEquiv.ofFinrankEq (R:=ZMod 2) E Tri dim
  let f (z : E×E) := e (z.1*z.2)
  have good := mul_complete (K:=E)
  have comp : Complete f := by
    refine ⟨e.surjective.comp good.1,?_⟩
    intro a ha v
    obtain ⟨b,rfl⟩ := e.surjective v
    obtain ⟨x,h⟩ := good.2 a ha b
    exact ⟨x,(e.map_add _ _).symm.trans (congrArg e h)⟩
  exact ⟨_,pad_complete (V:=Fin n → ZMod 2) comp⟩

noncomputable local instance : Fintype (GaloisField 2 3) := Fintype.ofFinite _

abbrev ExampleDomain (n : ℕ) := ((GaloisField 2 3) × (GaloisField 2 3)) × (Fin n → ZMod 2)

noncomputable local instance (n : ℕ) : Add (Finset (ZMod 2 × (ExampleDomain n × Tri))) := Finset.add

theorem graph_root_examples (n : ℕ) :
    ∃ (B : Finset (ExampleDomain n × Tri)) (u : ExampleDomain n × Tri)
      (A : Finset (ZMod 2 × (ExampleDomain n × Tri))),
      u≠0 ∧ B+B=univ.erase u ∧ A+A=modified B ∧
      B.card=256*2^n ∧ A.card=64*2^n+4 ∧ (slab {0} B).card=256*2^n+1 := by
  classical
  let E := GaloisField 2 3
  let W := ExampleDomain n
  have ce : Fintype.card E=8 := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),GaloisField.finrank 2 (by decide : 3≠0),ZMod.card]
    decide
  have cw : Fintype.card W=64*2^n := by simp [W,ExampleDomain,Fintype.card_prod,show Fintype.card (GaloisField 2 3)=8 from ce]
  obtain ⟨f,good⟩ := complete_three n
  have nz : ((1,1,1):Tri)≠0 := by decide
  obtain ⟨hole,root,k,size⟩ := graph_alternative f good four_hole.2.1 nz four_hole.2.2
  refine ⟨_,(0,(1,1,1)),_,fun h => nz (congrArg Prod.snd h),hole,root,?_,?_,?_⟩
  · rw [k,four_hole.1,cw]; ring
  · rw [size,four_hole.1,cw,Nat.add_comm]
  · rw [singleton_root_size,k,four_hole.1,cw]; ring

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.Tri
#print axioms Green51OneHoleRoots.fourSites
#print axioms Green51OneHoleRoots.four_hole
#print axioms Green51OneHoleRoots.complete_three
#print axioms Green51OneHoleRoots.ExampleDomain
#print axioms Green51OneHoleRoots.graph_root_examples
