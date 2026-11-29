import Green33LeeTwoTorsion

/-! The two-torsion bound for the actual quotient of a covering lattice. -/
namespace Green33TorsionDeficit
open Finset Green33AbelianDefect
open scoped Pointwise Classical

theorem lattice_torsion_surplus {n t:ℕ} (L:AddSubgroup (Fin n→ℤ)) [Finite ((Fin n→ℤ) ⧸ L)]
    (cover:∀ x:Fin n→ℤ,∃ y∈L,leeWeight (x-y)≤2) (volume:2*n^2+2*n+1≤L.index+t) :
    Nat.card {x:(Fin n→ℤ) ⧸ L // x+x=0}≤t+1 := by
  let G:=(Fin n→ℤ) ⧸ L
  let :Fintype G:=Fintype.ofFinite _
  let φ:(Fin n→ℤ)→+G:=QuotientAddGroup.mk' L
  let g (i:Fin n):G:=φ (Pi.single i 1)
  have full:leeOne g+leeOne g=univ:=by
    apply eq_univ_of_forall
    intro a
    obtain ⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective L a
    obtain ⟨y,hy,small⟩:=cover v
    have m:=radius_two_image φ small
    have z:φ y=0:=(QuotientAddGroup.eq_zero_iff y).mpr hy
    rwa [map_sub,z,sub_zero] at m
  have cap:=lee_torsion n g full
  have eq:Fintype.card G=L.index:=by rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  have count:(twoTorsion G).card=Nat.card {x:G // x+x=0}:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  change Nat.card {x:G // x+x=0}≤t+1
  omega

#print axioms lattice_torsion_surplus
end Green33TorsionDeficit
