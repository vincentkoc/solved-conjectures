import Erdos722QuotientFibrePermutations

/-! # An exact unmarked conjugacy invariant of the full point groups -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows SlopeCensus
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def centralCoordinates (W : RowSpace d) :
    (Over (common W).mkQ × (Cube d → Fibre)) ≃ Subgroup.centralizer (rowFields W) := by
  let pack (p : Over (common W).mkQ × (Cube d → Fibre)) : Subgroup.centralizer (rowFields W) :=
    ⟨pointForm p.1.1 1 p.2,(centralizer_iff W _).mpr ⟨_,_,fun x =>
      (coset_iff _ _ _).mp (p.1.2 x),rfl⟩⟩
  refine Equiv.ofBijective pack ⟨?_,?_⟩
  · rintro ⟨⟨b,hb⟩,t⟩ ⟨⟨c,hc⟩,u⟩ eq
    have atSite (x : Cube d) : (b x,move 1 0+t x)=(c x,move 1 0+u x) :=
      Equiv.congr_fun (congrArg Subtype.val eq) (x,0)
    have bc : b=c := Equiv.ext fun x => congrArg Prod.fst (atSite x)
    exact Prod.ext (Subtype.ext bc) (funext fun x => add_left_cancel (congrArg Prod.snd (atSite x)))
  · intro p
    obtain ⟨b,t,h,e⟩ := (centralizer_iff W _).mp p.2
    exact ⟨(⟨b,fun x => (coset_iff _ _ _).mpr (h x)⟩,t),Subtype.ext e.symm⟩

def centralOrder (d k : ℕ) := 4^(2^d)*((2^k).factorial)^(2^(d-k))

theorem centralizer_card (W : RowSpace d) :
    Nat.card (Subgroup.centralizer (rowFields W))=centralOrder d (dim (common W)) := by
  rw [←Nat.card_congr (centralCoordinates W),Nat.card_prod,over_card,mul_comm]
  have nf : Nat.card (Cube d → Fibre)=4^(2^d) := by simp [Cube,Fibre,Nat.card_eq_fintype_card]
  rw [nf,centralOrder]

theorem labelled_centralizer_card (g : Gauge d) (W : RowSpace d) :
    Nat.card (Subgroup.centralizer (rowGroup g W : Set (Perm (Fin (4*2^d)))))=
      centralOrder d (dim (common W)) := by
  let C := Subgroup.centralizer (rowGroup g W : Set (Perm (Fin (4*2^d))))
  let m := (labels g).permCongrHom
  have mem (p : Perm (Point d)) : m p∈C ↔ p∈Subgroup.centralizer (rowFields W) :=
    transport_centralizer m (row_chart g W) p
  let e : Subgroup.centralizer (rowFields W) ≃ C := {
    toFun := fun p => ⟨m p.1,(mem _).mpr p.2⟩
    invFun := fun q => ⟨m.symm q.1,(mem _).mp (by rw [m.apply_symm_apply]; exact q.2)⟩
    left_inv := fun p => Subtype.ext (m.symm_apply_apply p.1)
    right_inv := fun p => Subtype.ext (m.apply_symm_apply p.1) }
  exact (Nat.card_congr e).symm.trans (centralizer_card W)

theorem attainable_centralizer (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (z : Coordinates d) :
    Nat.card (Subgroup.centralizer (((labelledGroups hd g u) z).1 : Set (Perm (Fin (4*2^d)))))=
      centralOrder d (dim z.1) := by
  rw [labelled_group,labelled_centralizer_card,allRows_apply,(liftedRows z.1 z.2).2.2]

#print axioms centralCoordinates
#print axioms labelled_centralizer_card
#print axioms attainable_centralizer
end
end Erdos722.MotionNormalizer
