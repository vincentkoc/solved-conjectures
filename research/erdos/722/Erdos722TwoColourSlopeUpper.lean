import Erdos722TwoColourPlanePlacement
import Erdos722DisjointSlopeEditLower

/-! # Constructing simultaneous two-colour slope groups, including shared odd directions -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem reduced_placement (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e)
    (U V W Z : Submodule (ZMod 2) (Cube d)) (T : Finset (Cube d)) (nz : ∀ x∈T,x≠0)
    (cut : ∀ v,(Flat c W v ∧ Flat e Z v ∧ ∀ x∈T,VectorPass v x) ↔ Flat c U v ∧ Flat e V v)
    (budget : (Module.finrank (ZMod 2) W+1)/2+(Module.finrank (ZMod 2) Z+1)/2+T.card≤d) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤
      (Module.finrank (ZMod 2) W+1)/2+(Module.finrank (ZMod 2) Z+1)/2+T.card ∧
      automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V := by
  obtain ⟨P⟩ := exists_cover W
  obtain ⟨Q⟩ := exists_cover Z
  let J := (P.singles ⊕ Q.singles) ⊕ T
  let F : J → FreeRequest d := Sum.elim
    (Sum.elim (fun i : P.singles => colourRequest hd g u hc i.val (P.nz i i.prop))
              (fun i : Q.singles => colourRequest hd g u he i.val (Q.nz i i.prop)))
    (fun i : T => vectorRequest hd g u i.val (nz i i.prop))
  have rooms : P.planes.card+Q.planes.card+Fintype.card J ≤
      (Module.finrank (ZMod 2) W+1)/2+(Module.finrank (ZMod 2) Z+1)/2+T.card := by
    simp only [J,Fintype.card_sum,Fintype.card_coe]
    have := P.size
    have := Q.size
    omega
  have origin (B) (hb : B∈P.planes∪Q.planes) : (0 : Cube d)∈B.val :=
    (mem_union.mp hb).elim (P.origin B) (Q.origin B)
  have test (v : Datum d) :
      ((∀ B∈P.planes,PlanePass c v B) ∧ (∀ B∈Q.planes,PlanePass e v B) ∧ (∀ j,(F j).test v)) ↔
      Flat c U v ∧ Flat e V v := by
    have free_test : (∀ j : J,(F j).test v) ↔ (∀ x∈P.singles,slope c v x=0) ∧
        (∀ x∈Q.singles,slope e v x=0) ∧ ∀ x∈T,VectorPass v x := by
      constructor
      · intro h
        exact ⟨fun x hx => h (.inl (.inl ⟨x,hx⟩)),fun x hx => h (.inl (.inr ⟨x,hx⟩)),
          fun x hx => h (.inr ⟨x,hx⟩)⟩
      · rintro ⟨l,r,t⟩ ((i|i)|i)
        · exact l i i.prop
        · exact r i i.prop
        · exact t i i.prop
    rw [free_test,←cut,P.flat,Q.flat]
    tauto
  obtain ⟨b,small,group⟩ := install_planes hd g u hc he ne U V P.planes Q.planes origin F (rooms.trans budget) test
  exact ⟨b,small.trans rooms,group⟩

/-- Only a pair of odd ranks with disjoint direction spaces loses an edit to parity. -/
def editCount (U V : Submodule (ZMod 2) (Cube d)) : ℕ :=
  let r := Module.finrank (ZMod 2) U
  let s := Module.finrank (ZMod 2) V
  if Disjoint U V then (r+1)/2+(s+1)/2 else (r+s+1)/2

theorem count_le_dim (U V : Submodule (ZMod 2) (Cube d)) : editCount U V ≤ d := by
  have a : Module.finrank (ZMod 2) U≤d := by simpa [Cube] using U.finrank_le
  have b : Module.finrank (ZMod 2) V≤d := by simpa [Cube] using V.finrank_le
  dsimp only [editCount]
  split
  · rename_i dis
    have add := Submodule.finrank_sup_add_finrank_inf_eq U V
    have w : Module.finrank (ZMod 2) (U⊔V : Submodule (ZMod 2) (Cube d))≤d := by simpa [Cube] using (U⊔V).finrank_le
    rw [dis.eq_bot,finrank_bot,add_zero] at add
    omega
  · omega

theorem paired_upper (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U V : Submodule (ZMod 2) (Cube d)) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤editCount U V ∧
      automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V := by
  let r := Module.finrank (ZMod 2) U
  let s := Module.finrank (ZMod 2) V
  have cap := count_le_dim U V
  by_cases ordinary : (r+1)/2+(s+1)/2 = editCount U V
  · have lim : (r+1)/2+(s+1)/2+(∅ : Finset (Cube d)).card≤d := by simpa only [card_empty,add_zero,ordinary] using cap
    simpa only [card_empty,add_zero,←ordinary,r,s] using reduced_placement hd g u hc he ne U V U V ∅
      (by simp) (fun v => by simp) lim
  have shared : ¬Disjoint U V := fun dis => ordinary (by simp [r,s,editCount,dis])
  have val : editCount U V=(r+s+1)/2 := by simp [editCount,shared,r,s]
  rw [val] at ordinary
  obtain ⟨x,hxU,hxV,nx⟩ : ∃ x : Cube d,x∈U ∧ x∈V ∧ x≠0 := by
    by_contra fail
    apply shared
    apply Submodule.disjoint_def.mpr
    intro x hu hv
    by_contra nx
    exact fail ⟨x,hu,hv,nx⟩
  obtain ⟨W,rankW,flatW⟩ := peel U hxU nx
  obtain ⟨Z,rankZ,flatZ⟩ := peel V hxV nx
  have count : (Module.finrank (ZMod 2) W+1)/2+(Module.finrank (ZMod 2) Z+1)/2+({x} : Finset _).card=editCount U V := by
    rw [card_singleton,val]
    change Module.finrank (ZMod 2) W+1=r at rankW
    change Module.finrank (ZMod 2) Z+1=s at rankZ
    omega
  obtain ⟨b,lim,group⟩ := reduced_placement hd g u hc he ne U V W Z {x} (by simpa using nx)
    (fun v => by rw [flatW,flatZ];simp only [mem_singleton,forall_eq,both_bits hc he ne];tauto) (count ▸ cap)
  exact ⟨b,lim.trans_eq count,group⟩

#print axioms paired_upper
#print axioms count_le_dim
end
end Erdos722.DiagonalPeriods
