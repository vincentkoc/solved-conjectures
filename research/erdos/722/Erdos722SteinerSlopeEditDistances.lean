import Erdos722DirectionLineEdit
import Erdos722SlopeGroupConstruction
import Erdos722DirectionSlopeQuotients

/-! # Exact minimum number of Latin-table edits for every monochromatic direction subspace -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem exact_distance (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c : Fibre} (hc : c≠0) (U : Submodule (ZMod 2) (Cube d)) :
    IsLeast {n : ℕ | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
      automorphisms (design d hd b)=slopeGroup g c U} ((Module.finrank (ZMod 2) U+1)/2) := by
  let r := Module.finrank (ZMod 2) U
  have realize : ∃ b : AllFillings d,(changed (cosets g u) b).card≤(r+1)/2 ∧
      automorphisms (design d hd b)=slopeGroup g c U := by
    by_cases zero : r=0
    · have eq := Submodule.finrank_eq_zero.mp zero
      refine ⟨cosets g u,by simp [changed,zero],?_⟩
      subst U
      ext p
      constructor
      · intro h
        obtain ⟨v,rfl⟩ := (centre_points hd g u p).mp h
        exact ⟨v,(flat_iff ..).mpr bot_le,rfl⟩
      · rintro ⟨v,_,rfl⟩
        exact (centre_points hd g u _).mpr ⟨v,rfl⟩
    by_cases one : r=1
    · obtain ⟨T,card,nz,span⟩ := generators U
      obtain ⟨x,eq⟩ := card_eq_one.mp (card.trans one)
      rw [eq] at nz span
      obtain ⟨b,sz,grp⟩ := line_edit hd g u hc (show x≠0 by rintro rfl;exact nz (mem_singleton_self _))
      simp only [coe_singleton] at span
      exact ⟨b,by simp [sz,one],by rwa [←span]⟩
    exact rank_ge_two_edit hd g u hc U (show 2≤r by omega)
  obtain ⟨b,lim,eq⟩ := realize
  have lower (a : AllFillings d) (h : automorphisms (design d hd a)=slopeGroup g c U) :
      r≤2*(changed (cosets g u) a).card := minimum_edits_lower hd g u a hc U h
  constructor
  · exact ⟨b,by have := lower b eq; change _=(r+1)/2;omega,eq⟩
  · rintro n ⟨a,rfl,h⟩
    have := lower a h
    change (r+1)/2≤_
    omega

theorem maximal_distance (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    ∃ g : Gauge d,∃ u : BlockOffsets (cubeRule d),a=cosets g u ∧ ∀ c : Fibre,c≠0 →
      ∀ U : Submodule (ZMod 2) (Cube d),
      IsLeast {n : ℕ | ∃ b : AllFillings d,(changed a b).card=n ∧
        automorphisms (design d hd b)=slopeGroup g c U} ((Module.finrank (ZMod 2) U+1)/2) := by
  obtain ⟨g,_,all⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,eq⟩ := filling_from_gauge (pathArray d hd) a g fun t => (all t).mpr
  exact ⟨g,u,eq,fun c hc U => eq ▸ exact_distance hd g u hc U⟩

theorem full_direction_design (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {c : Fibre} (hc : c≠0) :
    ∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ (changed (cosets g u) b).card=(d+1)/2 ∧
      automorphisms (design d hd b)=slopeGroup g c ⊤ ∧ Nat.card (automorphisms (design d hd b))=2^(d+2) := by
  have dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Cube d))=d := by simp [Cube]
  obtain ⟨b,dist,eq⟩ := (exact_distance hd g u hc ⊤).1
  exact ⟨b,(design_rank d hd b).1,by rwa [dim] at dist,eq,by rw [eq,slope_order hc g,dim];congr 1;omega⟩

#print axioms exact_distance
#print axioms maximal_distance
#print axioms full_direction_design
end
end Erdos722.SlopeEdits
