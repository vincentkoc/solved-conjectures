import Erdos722SlopeProfileGeometry
import Erdos722UniformPointGroupSpectrum

/-! # Labelled attainable point groups and their relative indices -/
namespace Erdos722.SlopeCensus
open Equiv Module Finset ThreeColourRows FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport
  MaximalMotions EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Attainable (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :=
  {H : Subgroup (Perm (Fin (4*2^d))) //
    H≤automorphisms (design d hd (cosets g u)) ∧ (∀ w : Fibre,pointMap g (fun _ => w)∈H) ∧
    ∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ automorphisms (design d hd b)=H}

def pureGroups (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) : PureRows d ≃ Attainable hd g u := by
  let send := fun W : PureRows d => rowGroup g W.1
  have lands (W : PureRows d) : send W≤automorphisms (design d hd (cosets g u)) ∧
      (∀ w : Fibre,pointMap g (fun _ => w)∈send W) ∧
      ∃ b : AllFillings d,(design d hd b).IsBlockDesign 3 4 ∧ automorphisms (design d hd b)=send W := by
    obtain ⟨b,_,eq⟩ := pure_upper hd g u W.2
    exact ⟨centre_contains hd g u W.1,fun w => (mem_rowGroup g W.1 _).mpr
      (by simp [Annihilates,constants_zero]),b,(design_rank d hd b).1,eq⟩
  apply Equiv.ofBijective (fun W => (⟨send W,lands W⟩ : Attainable hd g u))
  constructor
  · intro a b eq
    exact Subtype.ext (rowGroup_injective g (congrArg Subtype.val eq))
  · intro H
    obtain ⟨W,⟨pure,eq⟩,_⟩ := (point_group_spectrum hd g u H.1 H.2.1 H.2.2.1).mp H.2.2.2
    exact ⟨⟨W,pure⟩,Subtype.ext eq⟩

def labelledGroups (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Coordinates d ≃ Attainable hd g u := (allRows d).trans (pureGroups hd g u)

theorem labelled_group (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (z : Coordinates d) :
    ((labelledGroups hd g u) z).1=rowGroup g (allRows d z).1 := rfl

theorem row_relative_index (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (W : RowSpace d) :
    (rowGroup g W).relIndex (automorphisms (design d hd (cosets g u)))=2^finrank F W := by
  let H := rowGroup g W
  let A := automorphisms (design d hd (cosets g u))
  have eq : Nat.card H=Nat.card (readRows W).ker := by
    symm
    let point := fun v : (readRows W).ker => (⟨pointMap g v.1,v.1,v.2,rfl⟩ : H)
    apply Nat.card_congr (Equiv.ofBijective point ?_)
    constructor
    · intro x y e
      exact Subtype.ext (pointMap_injective g (congrArg Subtype.val e))
    · rintro ⟨_,v,h,rfl⟩
      exact ⟨⟨v,h⟩,rfl⟩
  have ratio : Nat.card H*H.relIndex A=Nat.card A := by
    simpa only [Subgroup.relIndex_bot_left] using
      (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup (Perm (Fin (4*2^d)))) H A bot_le (centre_contains hd g u W))
  have card : Nat.card A=Nat.card (Datum d) := by rw [show Nat.card A=_ from coset_group_order hd g u];simp [Datum,Fibre]
  rw [eq,card] at ratio
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos (ratio.trans (readRows W).ker.card_mul_index.symm)).trans (row_index W)

#print axioms pureGroups
#print axioms labelledGroups
#print axioms row_relative_index
end
end Erdos722.SlopeCensus
