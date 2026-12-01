import Erdos722IsolatedPencilTests

/-! Each exceptional map has one accepted point. The disjoint contributions
from the individual points count all permutations with exactly one success. -/
namespace Erdos722.SublinePencils
open OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def exceptionalAt (E : Subfield K) [Fintype E] (t : OnePoint K) :=
  {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ ¬projectiveSemilinear u}

theorem exceptional_card (E : Subfield K) [Fintype E] (t : OnePoint K) :
    Nat.card (exceptionalAt E t) = Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} -
      Nat.card {u : Equiv.Perm (OnePoint K) // projectiveSemilinear u} := by
  let A := {u : Equiv.Perm (OnePoint K) // sendsPencil E u t}
  let P (u : A) := projectiveSemilinear u.val
  let neg : {u : A // ¬P u} ≃ exceptionalAt E t :=
    ⟨fun u ↦ ⟨u.val.val,u.val.property,u.property⟩,fun u ↦ ⟨⟨u.val,u.property.1⟩,u.property.2⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  let pos : {u : A // P u} ≃ {u : Equiv.Perm (OnePoint K) // projectiveSemilinear u} :=
    ⟨fun u ↦ ⟨u.val.val,u.property⟩,fun u ↦ ⟨⟨u.val,semi_sends_all u.property E t⟩,u.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  classical
  rw [←Nat.card_congr neg,←Nat.card_congr pos]
  change Nat.card {u : A // ¬P u}=Nat.card A-Nat.card {u : A // P u}
  let : Fintype A := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

theorem exactly_one_of_exception (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E)
    {t : OnePoint K} (u : exceptionalAt E t) : ∃! s,sendsPencil E u.val s :=
  ⟨t,u.property.1,fun _ hs ↦ isolated_pencil u.property.2 E E ep ep ec ec hs u.property.1⟩

theorem unique_excludes_full (E : Subfield K) [Fintype E] (u : Equiv.Perm (OnePoint K))
    (hu : ∃! t,sendsPencil E u t) : ¬projectiveSemilinear u := by
  intro hs
  exact infty_ne_coe (0:K) (hu.unique (semi_sends_all hs E ∞) (semi_sends_all hs E (↑(0:K))))

def forgetPole (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E)
    (h : Σ t,exceptionalAt E t) : {u : Equiv.Perm (OnePoint K) // ∃! s,sendsPencil E u s} :=
  ⟨h.2.val,exactly_one_of_exception E ep ec h.2⟩

theorem forget_pole_bijective (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E) :
    Function.Bijective (forgetPole E ep ec) := by
  constructor
  · rintro ⟨t,u⟩ ⟨s,v⟩ he
    have eq : u.val=v.val := congrArg Subtype.val he
    have ts := isolated_pencil u.property.2 E E ep ep ec ec u.property.1 (eq.symm ▸ v.property.1)
    subst s
    have same : u=v := Subtype.ext eq
    subst v
    rfl
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht,_⟩ := (show ∃! s,sendsPencil E u s from hu)
    exact ⟨⟨t,⟨u,ht,unique_excludes_full E u hu⟩⟩,rfl⟩

theorem exactly_one_count (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E)
    (t : OnePoint K) : Nat.card {u : Equiv.Perm (OnePoint K) // ∃! s,sendsPencil E u s} =
    (Fintype.card K+1)*(Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} -
      Nat.card {u : Equiv.Perm (OnePoint K) // projectiveSemilinear u}) := by
  classical
  have (a : OnePoint K) : Finite (exceptionalAt E a) := by unfold exceptionalAt; infer_instance
  rw [←Nat.card_congr (Equiv.ofBijective _ (forget_pole_bijective E ep ec)),Nat.card_sigma]
  simp only [exceptional_card,one_pencil_count E ep ec,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]
  rfl

#print axioms exceptionalAt
#print axioms exceptional_card
#print axioms exactly_one_of_exception
#print axioms unique_excludes_full
#print axioms forgetPole
#print axioms forget_pole_bijective
#print axioms exactly_one_count
end Erdos722.SublinePencils
