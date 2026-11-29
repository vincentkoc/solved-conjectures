import Erdos722RowPermutationGroups
import Erdos722UniformSurvivorRows

/-! # Intrinsic three-colour constraints and the point group of the maximal filling -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem annihilates_rows (v : Datum d) (U V T : Submodule (ZMod 2) (Cube d)) :
    Annihilates v (rows U V T) ↔ Flat (1,0) U v ∧ Flat (0,1) V v ∧ Flat (1,1) T v := by
  rw [Annihilates,rows_le_iff,flat_iff,flat_iff,flat_iff]
  have first (x : Cube d) : x∈firstSpace (rowForm v).ker ↔ slope (1,0) v x=0 := by
    have h := rowForm_colour v (1,0) x
    simp only [colourRow,one_smul,zero_smul] at h
    exact ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
  have second (x : Cube d) : x∈secondSpace (rowForm v).ker ↔ slope (0,1) v x=0 := by
    have h := rowForm_colour v (0,1) x
    simp only [colourRow,one_smul,zero_smul] at h
    exact ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
  have diag (x : Cube d) : x∈diagonalSpace (rowForm v).ker ↔ slope (1,1) v x=0 := by
    have h := rowForm_colour v (1,1) x
    simp only [colourRow,one_smul] at h
    exact ⟨fun a => h.symm.trans a,fun a => h.trans a⟩
  exact and_congr ⟨fun h _ hx => (first _).mp (h hx),fun h _ hx => (first _).mpr (h hx)⟩
    (and_congr ⟨fun h _ hx => (second _).mp (h hx),fun h _ hx => (second _).mpr (h hx)⟩
      ⟨fun h _ hx => (diag _).mp (h hx),fun h _ hx => (diag _).mpr (h hx)⟩)

theorem survivor_iff_intersection (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (W : RowSpace d) :
    (∀ v,v∈survivors hd g b ↔ Annihilates v W) ↔
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W := by
  constructor
  · intro trace
    ext p
    constructor
    · rintro ⟨center,h⟩
      obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp center
      exact (mem_rowGroup ..).mpr ((trace v).mp h)
    · rintro ⟨v,h,rfl⟩
      exact ⟨(centre_points hd g u _).mpr ⟨v,rfl⟩,(trace v).mpr ((readRows_kernel ..).mp h)⟩
  · intro eq v
    rw [←mem_rowGroup g W v,←eq,Subgroup.mem_inf,and_iff_right ((centre_points hd g u _).mpr ⟨v,rfl⟩)]
    rfl

theorem intersection_forces_pure (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (W : RowSpace d)
    (h : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=rowGroup g W) :
    purePart W=W := by
  have trace := (survivor_iff_intersection ..).mpr h
  obtain ⟨Z,⟨pure,t⟩,_⟩ := survivor_rows hd g u b (fun w => (trace _).mpr (by simp [Annihilates,constants_zero]))
  have eq : W=Z := annihilator_injective fun v => (trace v).symm.trans (t v)
  rwa [eq]

theorem full_forces_pure (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (W : RowSpace d) (h : automorphisms (design d hd b)=rowGroup g W) : purePart W=W := by
  apply intersection_forces_pure hd g u b W
  rw [h,inf_eq_right]
  rintro _ ⟨v,_,rfl⟩
  exact (centre_points hd g u _).mpr ⟨v,rfl⟩

#print axioms annihilates_rows
#print axioms survivor_iff_intersection
#print axioms intersection_forces_pure
#print axioms full_forces_pure
end
end Erdos722.ThreeColourRows
