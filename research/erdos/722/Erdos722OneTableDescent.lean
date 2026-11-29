import Erdos722EditKernelPointGroups

/-! # A one-table index-four intersection factors through one local period kernel -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem one_table_necessary (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (b : AllFillings d) (one : (changed (cosets g u) b).card≤1) (L : Datum d →+ Fibre)
    (onto : Function.Surjective L)
    (hit : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=jointCut g L) :
    ∃ B : Block d,∃ P : Word →+ Fibre,Function.Surjective P ∧ LocalCut P ∧ P.comp (restriction B)=L := by
  obtain ⟨C,_,_,_⟩ := block_pair_outside hd 0 0
  let _ : Nonempty (Block d) := ⟨C⟩
  obtain ⟨B,sub⟩ := card_le_one_iff_subset_singleton.mp one
  let q := gaugePull g B (b B)
  have cut (x : Datum d) : Period q (restriction B x) ↔ L x=0 := by
    rw [←(point_trace hd g u b L).mp hit x]
    refine ⟨fun ok D => ?_,fun all => all B⟩
    by_cases e : D=B
    · subst D;exact ok
    · have same : cosets g u D=b D := by
        by_contra h
        exact e (mem_singleton.mp (sub (mem_changed.mpr h)))
      rw [←same]
      exact (field_preserves hd g u (cosets g u) x).mp ((field_range g u hd _).mpr ⟨x,rfl⟩) D
  let R (_ : Unit) := restriction B
  have cert := necessary_certificate R (fun _ => restriction_onto B) L onto (fun _ => q)
    (fun x => by simpa only [R,forall_const] using cut x)
  rcases cert with ⟨_,P,sur,ok,atB⟩|⟨i,j,ne,_⟩
  · exact ⟨B,P,sur,ok,AddMonoidHom.ext atB⟩
  · exact (ne (Subsingleton.elim i j)).elim

#print axioms one_table_necessary
end
end Erdos722.EditRadius
