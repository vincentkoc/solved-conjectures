import Erdos722PureSlopeConstruction
import Erdos722ThreeColourEditLower

/-! # Uniform-translation point groups and their exact edit distances in Steiner quadruple fillings -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem centre_contains (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (W : RowSpace d) :
    rowGroup g W≤automorphisms (design d hd (cosets g u)) := by
  rintro _ ⟨v,_,rfl⟩
  exact (centre_points hd g u _).mpr ⟨v,rfl⟩

/-- The same minimum for the full point group and for its intersection with the original one. -/
theorem exact_row_distance (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {W : RowSpace d}
    (pure : purePart W=W) :
    IsLeast {n : ℕ | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
      automorphisms (design d hd b)=rowGroup g W} (rowCost W) ∧
    IsLeast {n : ℕ | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W} (rowCost W) := by
  have low (b : AllFillings d) (meet : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W) :=
    rowCost_lower hd g u b W ((survivor_iff_intersection ..).mpr meet)
  have meet (b : AllFillings d) (h : automorphisms (design d hd b)=rowGroup g W) :
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W := by
    rw [h,inf_eq_right.mpr (centre_contains hd g u W)]
  obtain ⟨b,lim,h⟩ := pure_upper hd g u pure
  have eq := lim.antisymm (low b (meet b h))
  exact ⟨⟨⟨b,eq,h⟩,fun _ ⟨a,n,h⟩ => n ▸ low a (meet a h)⟩,
    ⟨⟨b,eq,meet b h⟩,fun _ ⟨a,n,h⟩ => n ▸ low a h⟩⟩

/-- Among subgroups of the original point group containing every uniform translation,
the realizable ones are in bijection with row spaces spanned by their pure directions. -/
theorem point_group_spectrum (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (H : Subgroup (Perm (Fin (4*2^d)))) (sub : H≤automorphisms (design d hd (cosets g u)))
    (constants : ∀ w : Fibre,pointMap g (fun _ => w)∈H) :
    (∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ automorphisms (design d hd b)=H) ↔
      ∃! W : RowSpace d,purePart W=W ∧ rowGroup g W=H := by
  constructor
  · rintro ⟨b,_,grp⟩
    obtain ⟨W,⟨pure,trace⟩,_⟩ := survivor_rows hd g u b (fun w => show pointMap g (fun _ => w)∈_ from grp ▸ constants w)
    have eq := (survivor_iff_intersection hd g u b W).mp trace
    rw [grp,inf_eq_right.mpr sub] at eq
    exact ⟨W,⟨pure,eq.symm⟩,fun Z h => rowGroup_injective g (h.2.trans eq)⟩
  · rintro ⟨W,⟨pure,rfl⟩,_⟩
    obtain ⟨b,_,h⟩ := pure_upper hd g u pure
    exact ⟨b,(design_rank d hd b).1,h⟩

theorem intersection_spectrum (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (W : RowSpace d) :
    (∃ b : AllFillings d,automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W) ↔
      purePart W=W := by
  constructor
  · rintro ⟨b,h⟩
    exact intersection_forces_pure hd g u b W h
  · intro pure
    obtain ⟨b,_,grp⟩ := (exact_row_distance hd g u pure).2.1
    exact ⟨b,grp⟩

#print axioms exact_row_distance
#print axioms point_group_spectrum
#print axioms intersection_spectrum
end
end Erdos722.ThreeColourRows
