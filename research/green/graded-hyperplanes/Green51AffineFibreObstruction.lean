import Green51TwoHyperplanes
import Green51SingleDeletion
import Green51OneTwoMissing

/-! # A single missing direction excludes every complete affine fibre -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51HyperplaneForms Finset
open scoped Pointwise Classical
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

theorem no_complete_fibre (large : 2<Fintype.card V) (B : Finset V) (u : V)
    (only : B+B=univ.erase u) (l : V →ₗ[F] F) (nonzero : l≠0) (s : F) :
    ¬∀ x, l x=s → x∈B := by
  intro full
  have miss : u∉B+B := by simp [only]
  obtain ⟨v,hv⟩ := separates nonzero nonzero
  have lv : l v=1 := hv.1
  have flip (x : V) (hx : x∈B) : x+u∉B := by
    intro h
    exact miss (mem_add.mpr ⟨x,hx,x+u,h,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩)
  let z := s • v
  have lz : l z=s := by simp [z,map_smul,lv]
  have lu : l u=1 := (bit _).resolve_left (fun eq =>
    flip z (full z lz) (full _ (by rw [map_add,eq,add_zero,lz])))
  have labels (x : V) (hx : x∈B) : l x=s := by
    by_contra ne
    apply flip x hx
    apply full
    rw [map_add,lu]
    rcases bit (l x) with a|a <;> rcases bit s with b|b <;> simp_all [ZModModule.add_self]
  have outside (x : V) (hx : l x=1) : x=u := by
    by_contra ne
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (only.symm ▸ mem_erase.mpr ⟨ne,mem_univ _⟩)
    have h0 : l x=0 := by rw [←eq,map_add,labels a ha,labels b hb,ZModModule.add_self]
    exact zero_ne_one (h0.symm.trans hx)
  have inj : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have same := outside (u+x) (by rw [map_add,lu,hx,add_zero])
    exact add_left_cancel (same.trans (add_zero u).symm)
  have h := Fintype.card_le_of_injective l inj
  rw [show Fintype.card F=2 by decide] at h
  omega

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.no_complete_fibre
