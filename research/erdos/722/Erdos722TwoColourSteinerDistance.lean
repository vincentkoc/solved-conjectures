import Erdos722TwoColourSlopeUpper
import Erdos722DiagonalCubeCount

/-! # Exact two-colour edit distances in the full point group of a Steiner quadruple system -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem two_colour_distance (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U V : Submodule (ZMod 2) (Cube d)) :
    IsLeast {n : ℕ | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
      automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V} (editCount U V) := by
  have lower (b : AllFillings d) (hit : automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V) :
      editCount U V ≤ (changed (cosets g u) b).card := by
    have sub : slopeGroup g c U ⊓ slopeGroup g e V≤automorphisms (design d hd (cosets g u)) :=
      fun p h => by obtain ⟨v,_,rfl⟩ := h.1;exact (centre_points hd g u _).mpr ⟨v,rfl⟩
    have eq : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=
        slopeGroup g c U ⊓ slopeGroup g e V := by rw [hit,inf_eq_right.mpr sub]
    dsimp only [editCount]
    split
    · exact disjoint_lower hd g u b hc he ne U V ‹_› eq
    · have h := paired_lower hd g u b hc he ne U V eq
      omega
  obtain ⟨b,lim,group⟩ := paired_upper hd g u hc he ne U V
  exact ⟨⟨b,lim.antisymm (lower b group),group⟩,fun _ ⟨a,dist,grp⟩ => dist ▸ lower a grp⟩

theorem maximal_two_colour_distance (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    ∃ g : Gauge d,∃ u : BlockOffsets (cubeRule d),a=cosets g u ∧ ∀ c e : Fibre,c≠0 → e≠0 → c≠e →
      ∀ U V : Submodule (ZMod 2) (Cube d),
      IsLeast {n : ℕ | ∃ b : AllFillings d,(changed a b).card=n ∧
        automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V} (editCount U V) := by
  obtain ⟨g,_,keep⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,eq⟩ := filling_from_gauge (pathArray d hd) a g fun t => (keep t).mpr
  exact ⟨g,u,eq,fun _ _ hc he ne U V => eq ▸ two_colour_distance hd g u hc he ne U V⟩

theorem identical_count (U : Submodule (ZMod 2) (Cube d)) : editCount U U=Module.finrank (ZMod 2) U := by
  dsimp only [editCount]
  split
  · rename_i h
    rw [disjoint_self.mp h,finrank_bot]
  · omega

theorem constant_translation_design (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) :
    ∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ (changed (cosets g u) b).card=d ∧
      automorphisms (design d hd b)=slopeGroup g c ⊤ ⊓ slopeGroup g e ⊤ ∧
      Nat.card (automorphisms (design d hd b))=4 := by
  have dim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Cube d))=d := by simp [Cube]
  obtain ⟨b,dist,grp⟩ := (two_colour_distance hd g u hc he ne ⊤ ⊤).1
  exact ⟨b,(design_rank d hd b).1,by rwa [identical_count,dim] at dist,grp,by
    rw [grp,paired_order hc he ne,dim,show 2*(d+1)-(d+d)=2 by omega]
    rfl⟩

#print axioms two_colour_distance
#print axioms maximal_two_colour_distance
#print axioms identical_count
#print axioms constant_translation_design
end
end Erdos722.DiagonalPeriods
