import Erdos722SharedPlaneEdits
import Erdos722MixedEditPlacement

/-! # Placing two arbitrary collections of plane constraints without block collisions -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private theorem regroup {α : Type*} [DecidableEq α] (P Q : Finset α) (p q : α → Prop) :
    ((∀ i : ((P \ Q) ∪ (Q \ P) : Finset α),if i.val∈P then p i else q i) ∧
      (∀ i : (P∩Q : Finset α),p i ∧ q i)) ↔ (∀ i∈P,p i) ∧ (∀ i∈Q,q i) := by
  simp only [Subtype.forall,mem_union,mem_sdiff,mem_inter]
  grind

theorem install_planes {J : Type*} [Fintype J] (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U V : Submodule (ZMod 2) (Cube d))
    (P Q : Finset (Block d)) (hz : ∀ B∈P∪Q,(0 : Cube d)∈B.val) (F : J → FreeRequest d)
    (budget : P.card+Q.card+Fintype.card J≤d)
    (test : ∀ v,((∀ B∈P,PlanePass c v B) ∧ (∀ B∈Q,PlanePass e v B) ∧ (∀ j,(F j).test v)) ↔
      Flat c U v ∧ Flat e V v) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤P.card+Q.card+Fintype.card J ∧
        automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V := by
  classical
  let D := (P \ Q) ∪ (Q \ P)
  let H := P∩Q
  let col (B : Block d) := if B∈P then c else e
  have zD (B : D) : (0 : Cube d)∈B.val.val := by
    apply hz
    rcases mem_union.mp B.prop with h|h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    · exact mem_union_right _ (mem_sdiff.mp h).1
  have zH (B : H) : (0 : Cube d)∈B.val.val := hz B.val (mem_union_left _ (mem_inter.mp B.prop).1)
  choose fixed off dirs using fun B : D => off_origin_plane hd B.val (zD B)
  have inj : Function.Injective fixed := fun i j h =>
    Subtype.ext (Subtype.ext ((dirs i).symm.trans ((congrArg directionsOf h).trans (dirs j))))
  have colour_ne (B : D) : col B.val≠0 := by dsimp [col];split <;> assumption
  choose q qtest using fun B : D => plane_table (colour_ne B)
  have fixed_test (v : Datum d) (B : D) :
      Period (q B) (restriction (fixed B) v) ↔ PlanePass (col B.val) v B.val := by
    rw [qtest,affine_colours hd g u,dirs]
    rfl
  choose axes nz dual using fun B : H => paired_plane hc he ne B.val (zH B)
  let allF : (H × Fin 2) ⊕ J → FreeRequest d :=
    Sum.elim (fun j => vectorRequest hd g u (axes j.1 j.2) (nz _ _)) F
  have count : Fintype.card D+Fintype.card ((H × Fin 2) ⊕ J)=P.card+Q.card+Fintype.card J := by
    have dis : Disjoint (P \ Q) (Q \ P) := by rw [disjoint_left];intro x a b;exact (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
    simp only [D,H,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_union_of_disjoint dis]
    have x := card_sdiff_add_card_inter P Q
    have y := card_sdiff_add_card_inter Q P
    rw [inter_comm Q P] at y
    omega
  have trace (v : Datum d) :
      ((∀ i,Period (q i) (restriction (fixed i) v)) ∧ (∀ j,(allF j).test v)) ↔ Flat c U v ∧ Flat e V v := by
    rw [←test,Sum.forall,Prod.forall]
    simp only [allF,Sum.elim_inl,Sum.elim_inr,vectorRequest,fixed_test]
    change ((∀ i : D,PlanePass (col i.val) v i.val) ∧ (∀ a : H,∀ i,VectorPass v (axes a i)) ∧ _) ↔ _
    simp only [dual]
    have fix (i : D) : PlanePass (col i.val) v i.val ↔
        (if i.val∈P then PlanePass c v i.val else PlanePass e v i.val) := by dsimp [col];split <;> rfl
    simp_rw [fix]
    rw [←and_assoc,regroup, and_assoc]
  simpa only [count] using assemble hd g u c e U V fixed inj off q allF (by rwa [count]) trace

#print axioms install_planes
end
end Erdos722.DiagonalPeriods
