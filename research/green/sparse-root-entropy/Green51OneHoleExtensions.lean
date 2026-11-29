import Green51DenseAlternativeRows
import Mathlib.Data.Finset.Max

/-! # Extending any one-hole row to a half-size row while preserving its missing direction -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Green51ExceptionalRoots Green51OneHoleRoots
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem avoid_partner (u : V) (B : Finset V) : u∉B+B ↔ ∀ x∈B, u+x∉B := by
  constructor
  · intro miss x hx hy
    exact miss ((show (u+x)+x=u by rw [add_assoc,ZModModule.add_self,add_zero]) ▸ add_mem_add hy hx)
  · intro sep hit
    obtain ⟨x,hx,y,hy,h⟩ := mem_add.mp hit
    have xy : u+x=y := by rw [←h,add_right_comm,ZModModule.add_self,zero_add]
    exact sep x hx (xy.symm ▸ hy)

theorem partner_insert {u x : V} (nz : u≠0) {B : Finset V} (miss : u∉B+B) (free : u+x∉B) :
    u∉insert x B+insert x B := by
  apply (avoid_partner ..).mpr
  intro y hy hz
  rcases mem_insert.mp hy with rfl|hy
  · rcases mem_insert.mp hz with eq|bad
    · exact nz (add_right_cancel (eq.trans (zero_add _).symm))
    · exact free bad
  · rcases mem_insert.mp hz with eq|old
    · have partner : u+x=y := by rw [←eq,←add_assoc,ZModModule.add_self,zero_add]
      exact free (partner.symm ▸ hy)
    · exact (avoid_partner ..).mp miss y hy old

theorem maximal_row {u : V} (nu : u≠0) {B : Finset V} (miss : u∉B+B) :
    ∃ J : Finset V, B⊆J ∧ u∉J+J ∧ 2*J.card=Fintype.card V := by
  let candidates := (univ : Finset (Finset V)).filter fun T => B⊆T ∧ u∉T+T
  have home : B∈candidates := mem_filter.mpr ⟨mem_univ _,Subset.rfl,miss⟩
  obtain ⟨J,hj,maxi⟩ := exists_max_image candidates card ⟨B,home⟩
  obtain ⟨_,inc,avoid⟩ := mem_filter.mp hj
  have covers (x : V) (hx : x∉J) : u+x∈J := by
    by_contra free
    have h := maxi (insert x J) (mem_filter.mpr ⟨mem_univ _,inc.trans (subset_insert ..),partner_insert nu avoid free⟩)
    rw [card_insert_of_notMem hx] at h
    omega
  have part : J∪J.image (u+·)=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x∈J
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_image.mpr ⟨u+x,covers x hx,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩)
  have dis : Disjoint J (J.image (u+·)) := by
    apply disjoint_left.mpr
    intro x hx h'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
    exact (avoid_partner ..).mp avoid y hy hx
  have sz := congrArg card part
  rw [card_union_of_disjoint dis,card_image_of_injective _ (add_right_injective _),card_univ] at sz
  exact ⟨J,inc,avoid,by omega⟩

theorem monotone_hole {B U J : Finset V} {u : V} (hole : B+B=univ.erase u) (miss : u∉J+J)
    (l : B⊆U) (r : U⊆J) : U+U=univ.erase u := by
  apply Subset.antisymm _ (hole ▸ add_subset_add l l)
  intro a ha
  exact mem_erase.mpr ⟨fun eq => miss (eq ▸ add_subset_add r r ha),mem_univ _⟩

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.avoid_partner
#print axioms Green51SparseRootEntropy.partner_insert
#print axioms Green51SparseRootEntropy.maximal_row
#print axioms Green51SparseRootEntropy.monotone_hole
