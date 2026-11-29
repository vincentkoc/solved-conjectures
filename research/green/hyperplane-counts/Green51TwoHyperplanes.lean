import Green51HyperplaneForms

/-! # The unique simultaneous exception for two hyperplanes -/

open scoped Pointwise

namespace Green51HyperplaneForms
open Finset
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] [Fintype G] in
theorem separates {l m : G →ₗ[F] F} (pos : l≠0) (diff : l≠m) :
    ∃ w, l w=1 ∧ m w=0 := by
  classical
  by_contra! none
  have subset (x : G) (hx : l x=1) : m x=1 := (bit _).resolve_left (none x hx)
  obtain ⟨b,hb⟩ : ∃ b, l b=1 := by
    by_contra! h
    exact pos (LinearMap.ext fun x => (bit _).resolve_right (h x))
  apply diff
  ext x
  rcases bit (l x) with hx|hx
  · rcases bit (m x) with hy|hy
    · exact hx.trans hy.symm
    · have a : l (b+x)=1 := by simp [map_add,hb,hx]
      have e := subset (b+x) a
      simp [map_add,subset b hb,hy] at e
  · exact hx.trans (subset x hx).symm

omit [DecidableEq G] in
theorem planes_not_contained {l m : G →ₗ[F] F} (pos : m≠0) (diff : m≠l) :
    ¬plane l ⊆ plane m := by
  obtain ⟨z,mz,lz⟩ := separates pos diff
  intro sub
  have zz := (mem_plane m z).1 (sub ((mem_plane l z).2 lz))
  simp_all

/-- The union of two distinct hyperplanes is the only nonsumset containing both. -/
theorem two_planes {l m : G →ₗ[F] F} (pl : l≠0) (pm : m≠0) (diff : l≠m)
    (S : Finset G) (covered : plane l ∪ plane m ⊆ S) :
    (¬∃ A : Finset G, A+A=S) ↔ S=plane l ∪ plane m := by
  classical
  have full : plane l ⊆ S := Subset.trans subset_union_left covered
  have other : plane m ⊆ S := Subset.trans subset_union_right covered
  obtain ⟨w,lw,mw⟩ := separates pl diff
  constructor
  · intro bad
    apply Subset.antisymm _ covered
    intro b hb
    by_contra miss
    have lb : l b=1 := (bit _).resolve_left fun h => miss (mem_union_left _ ((mem_plane ..).2 h))
    have mb : m b=1 := (bit _).resolve_left fun h => miss (mem_union_right _ ((mem_plane ..).2 h))
    apply bad ((form_recognition l S full).2 (Or.inr ?_))
    apply Subset.antisymm (off_square l S)
    intro z hz
    have lz := (mem_plane ..).1 hz
    rcases bit (m z) with mz|mz
    · have p : w ∈ off l S := (mem_off ..).2 ⟨other ((mem_plane ..).2 mw),lw⟩
      have p' : w+z ∈ off l S := (mem_off ..).2 ⟨other ((mem_plane ..).2 (by simp [map_add,mw,mz])),by simp [map_add,lw,lz]⟩
      exact mem_add.mpr ⟨_,p,_,p',by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
    · have p : b ∈ off l S := (mem_off ..).2 ⟨hb,lb⟩
      have p' : b+z ∈ off l S := (mem_off ..).2 ⟨other ((mem_plane ..).2 (by rw [map_add,mb,mz]; decide)),by simp [map_add,lb,lz]⟩
      exact mem_add.mpr ⟨_,p,_,p',by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
  · rintro rfl root
    rcases (form_recognition _ _ full).1 root with empty|square
    · have h := (mem_off l (plane l ∪ plane m) w).2 ⟨mem_union_right _ ((mem_plane ..).2 mw),lw⟩
      simp [empty] at h
    · apply planes_not_contained pm diff.symm
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (square.symm ▸ hz)
      have zero (v : G) (hv : v ∈ off l (plane l ∪ plane m)) : m v=0 := by
        obtain ⟨hp,lv⟩ := (mem_off ..).1 hv
        rcases mem_union.mp hp with h|h
        · have := (mem_plane ..).1 h
          simp_all
        · exact (mem_plane ..).1 h
      exact (mem_plane ..).2 (by rw [map_add,zero x hx,zero y hy,zero_add])

theorem third_plane {l m k : G →ₗ[F] F} (lpos : l≠0) (mpos : m≠0)
    (lk : l≠k) (mk : m≠k) : ¬ plane k ⊆ plane l ∪ plane m := by
  obtain ⟨x,lx,kx⟩ := separates lpos lk
  obtain ⟨y,my,ky⟩ := separates mpos mk
  intro sub
  have cover (z : G) (kz : k z=0) : l z=0 ∨ m z=0 := by
    simpa only [mem_union,mem_plane] using sub ((mem_plane k z).2 kz)
  have mx := (cover x kx).resolve_left (by simp [lx])
  have ly := (cover y ky).resolve_right (by simp [my])
  have h := cover (x+y) (by simp [map_add,kx,ky])
  simp [map_add,lx,ly,mx,my] at h

end Green51HyperplaneForms

#print axioms Green51HyperplaneForms.separates
#print axioms Green51HyperplaneForms.planes_not_contained
#print axioms Green51HyperplaneForms.two_planes
#print axioms Green51HyperplaneForms.third_plane
