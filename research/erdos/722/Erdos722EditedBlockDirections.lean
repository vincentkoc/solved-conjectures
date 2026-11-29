import Erdos722SteinerSlopeWitnesses

/-! # Each edited Steiner block can constrain at most two independent base directions -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def site (B : Block d) (j : Fin 3) := (siteOrder d B j.castSucc).val

def direction (B : Block d) (i : Fin 2) : Cube d := site B i.succ-site B 0

def directionSpan (S : Finset (Block d)) : Submodule (ZMod 2) (Cube d) :=
  Submodule.span _ (Set.range fun z : S × Fin 2 => direction z.1.val z.2)

theorem direction_rank (S : Finset (Block d)) :
    Module.finrank (ZMod 2) (directionSpan S) ≤ 2*S.card := by
  calc
    _ ≤ Fintype.card (↥S × Fin 2) := finrank_range_le_card (R:=ZMod 2) (fun z : ↥S × Fin 2 => direction z.1.val z.2)
    _ = _ := by simp [Fintype.card_prod,Nat.mul_comm]

theorem restrict_probe {S : Finset (Block d)} {B : Block d} (mem : B∈S)
    {f : Module.Dual (ZMod 2) (Cube d)} (zero : ∀ x∈directionSpan S,f x=0) (w : Fibre) :
    restriction B (probe f w)=restriction B (fun _ => f (site B 0) • w) := by
  funext j
  change MaximalMotions.interpolate (probe f w) (site B j)=MaximalMotions.interpolate (fun _ => f (site B 0) • w) (site B j)
  rw [interpolate_probe,interpolate_const]
  apply congrArg (fun a : ZMod 2 => a • w)
  refine Fin.cases rfl (fun i => ?_) j
  have h : direction B i∈directionSpan S :=
    Submodule.subset_span ⟨(⟨B,mem⟩,i),rfl⟩
  simpa only [direction,map_sub,sub_eq_zero] using zero _ h

theorem necessary_span (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    {c : Fibre} (hc : c≠0) (U : Submodule (ZMod 2) (Cube d))
    (trace : ∀ v,pointMap g v∈automorphisms (design d hd b) ↔ Flat c U v) :
    U ≤ directionSpan (changed (cosets g u) b) := by
  by_contra fail
  obtain ⟨f,w,zero,out⟩ := separates hc fail
  apply out
  apply (trace _).mp
  apply (labelledShift_mem hd b _).mpr
  apply (field_preserves hd g u b _).mpr
  intro B
  by_cases h : B∈changed (cosets g u) b
  · rw [restrict_probe h zero w]
    let v : Datum d := fun _ => f (site B 0) • w
    have fixed := (trace v).mpr (flat_const c U _)
    exact (field_preserves hd g u b v).mp ((labelledShift_mem hd b _).mp fixed) B
  · have eq : cosets g u B=b B := by simpa [changed] using h
    rw [←eq]
    exact (field_preserves hd g u (cosets g u) _).mp ((field_range g u hd _).mpr ⟨_,rfl⟩) B

theorem minimum_edits_lower (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    {c : Fibre} (hc : c≠0) (U : Submodule (ZMod 2) (Cube d))
    (group : automorphisms (design d hd b)=slopeGroup g c U) :
    Module.finrank (ZMod 2) U ≤ 2*(changed (cosets g u) b).card := by
  have sub := necessary_span hd g u b hc U (fun v => by rw [group,field_mem_slope])
  exact (Submodule.finrank_mono sub).trans (direction_rank _)

#print axioms necessary_span
#print axioms minimum_edits_lower
end
end Erdos722.SlopeEdits
