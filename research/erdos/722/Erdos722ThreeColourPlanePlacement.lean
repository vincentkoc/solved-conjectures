import Erdos722RowTestPlacement
import Erdos722CentreRowObstruction
import Erdos722TwoColourDirectionCovers

/-! # Three scalar plane covers with pairwise intersections of dimension at most one -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def primary (i : Fin 3) : Fibre := ![(1,0),(0,1),(1,1)] i
theorem primary_ne (i : Fin 3) : primary i≠0 := by fin_cases i <;> decide

theorem cover_inside {U : Submodule (ZMod 2) (Cube d)} (P : Cover U) {B : Block d} (hb : B∈P.planes)
    {x : Cube d} (hx : x∈B.val) : x∈U := by
  apply (vanishing_iff U x).mp
  intro f hf
  let c : Fibre := (1,0)
  have h : Flat c U (probe f c) := (probe_flat_iff ..).mpr (Or.inr hf)
  have e := ((P.flat c _).mp h).1 B hb x hx
  simpa [probe_slope,c,dot] using e

theorem cover_apart {U V : Submodule (ZMod 2) (Cube d)} (P : Cover U) (Q : Cover V)
    (rank : Module.finrank (ZMod 2) ↥(U⊓V)≤1) : Disjoint P.planes Q.planes := by
  apply disjoint_left.mpr
  intro B hp hq
  let K := U⊓V
  have inside (x : B.val) : x.val∈K := ⟨cover_inside P hp x.prop,cover_inside Q hq x.prop⟩
  let f (x : B.val) : K := ⟨x.val,inside x⟩
  have bound := Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : K => z.val) h))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,(cubeRule d).isBlockDesign.1 _ B.prop,
    Module.natCard_eq_pow_finrank (K:=ZMod 2)] at bound
  have small : (2:ℕ)^Module.finrank (ZMod 2) K≤2^1 := Nat.pow_le_pow_right (by decide) rank
  norm_num at bound small
  omega

theorem three_covers (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (W : RowSpace d)
    (A : Fin 3 → Submodule (ZMod 2) (Cube d)) (T : Finset (Cube d)) (nz : ∀ x∈T,x≠0)
    (apart : ∀ i j,i≠j → Module.finrank (ZMod 2) ↥(A i⊓A j)≤1)
    (trace : ∀ v, ((∀ i,Flat (primary i) (A i) v) ∧ ∀ x∈T,VectorPass v x) ↔ Annihilates v W)
    (room : (∑ i,(Module.finrank (ZMod 2) (A i)+1)/2)+T.card≤d) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤(∑ i,(Module.finrank (ZMod 2) (A i)+1)/2)+T.card ∧
      automorphisms (design d hd b)=rowGroup g W := by
  let P (i : Fin 3) : Cover (A i) := Classical.choice (exists_cover (A i))
  let I := (i : Fin 3) × ↥(P i).planes
  let J := ((i : Fin 3) × ↥(P i).singles) ⊕ T
  let F : J → FreeRequest d := Sum.elim
    (fun j => colourRequest hd g u (primary_ne j.1) j.2.val ((P j.1).nz j.2.val j.2.prop))
    (fun x : T => vectorRequest hd g u x.val (nz x x.prop))
  let base (i : I) : Block d := i.2.val
  have ib : Function.Injective base := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change a.val=b.val at eq
    by_cases h : i=j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext eq)
    · exact (disjoint_left.mp (cover_apart (P i) (P j) (apart i j h)) a.prop (eq ▸ b.prop)).elim
  choose B off dirs using fun i : I => off_origin_plane hd (base i) ((P i.1).origin _ i.2.prop)
  have inj : Function.Injective B := fun i j eq => ib (Subtype.ext ((dirs i).symm.trans ((congrArg directionsOf eq).trans (dirs j))))
  choose q qt using fun i : I => plane_table (primary_ne i.1)
  have placed (v : Datum d) (i : I) : Period (q i) (restriction (B i) v) ↔ PlanePass (primary i.1) v (base i) := by
    rw [qt,affine_colours hd g u,dirs]
    rfl
  have size : Fintype.card I+Fintype.card J≤(∑ i,(Module.finrank (ZMod 2) (A i)+1)/2)+T.card := by
    simp only [I,J,Fintype.card_sigma,Fintype.card_sum,Fintype.card_coe,←add_assoc,←sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => (P i).size) _
  have test (v : Datum d) : ((∀ i,Period (q i) (restriction (B i) v)) ∧ ∀ j,(F j).test v) ↔ Annihilates v W := by
    rw [←trace]
    constructor
    · rintro ⟨planes,free⟩
      refine ⟨fun i => ((P i).flat _ _).mpr ⟨?_,?_⟩,fun x hx => free (.inr ⟨x,hx⟩)⟩
      · exact fun B hB => (placed v ⟨i,B,hB⟩).mp (planes ⟨i,B,hB⟩)
      · exact fun x hx => free (.inl ⟨i,x,hx⟩)
    · rintro ⟨h,vector⟩
      have each (i) := ((P i).flat _ _).mp (h i)
      refine ⟨fun i => (placed v i).mpr ((each i.1).1 _ i.2.prop),?_⟩
      rintro (i|x)
      · exact (each i.1).2 _ i.2.prop
      · exact vector x x.prop
  obtain ⟨b,sz,eq⟩ := assemble_rows hd g u W B inj off q F (size.trans room) test
  exact ⟨b,sz.trans size,eq⟩

#print axioms cover_apart
#print axioms three_covers
end
end Erdos722.ThreeColourRows
