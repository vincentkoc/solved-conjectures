import Green51HyperplaneSlabs

/-! # Recognition in the kernel of a binary linear form -/

open scoped Pointwise

namespace Green51HyperplaneForms
open Finset
open scoped Classical Pointwise
abbrev F := ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def plane (l : G →ₗ[F] F) : Finset G := univ.filter fun x => l x=0
def off (l : G →ₗ[F] F) (S : Finset G) := S.filter fun x => l x=1

theorem bit (t : F) : t=0 ∨ t=1 :=
  (show ∀ a : F, a=0 ∨ a=1 by decide) t

omit [DecidableEq G] in
theorem mem_plane (l : G →ₗ[F] F) (x : G) : x ∈ plane l ↔ l x=0 := by simp [plane]
omit [DecidableEq G] [Fintype G] in
theorem mem_off (l : G →ₗ[F] F) (S : Finset G) (x : G) :
    x ∈ off l S ↔ x ∈ S ∧ l x=1 := by simp [off]

theorem off_square (l : G →ₗ[F] F) (S : Finset G) : off l S + off l S ⊆ plane l := by
  rintro _ h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
  rw [mem_plane,map_add,(mem_off ..).1 hx |>.2,(mem_off ..).1 hy |>.2]
  decide

theorem root_necessity (l : G →ₗ[F] F) (S A : Finset G) (full : plane l ⊆ S) (root : A+A=S)
    (hb : (off l S).Nonempty) : off l S + off l S = plane l := by
  apply Subset.antisymm (off_square l S)
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hbS,b₁⟩ := (mem_off ..).1 hb
  obtain ⟨a,ha,d,hd,bEq⟩ := mem_add.mp (root.symm ▸ hbS)
  have opposite : l a + l d = 1 := by rwa [←map_add,bEq]
  intro z hz
  have z₀ := (mem_plane ..).1 hz
  obtain ⟨x,hx,y,hy,xy⟩ := mem_add.mp (root.symm ▸ full hz)
  have same : l x = l y := by
    have m : l x+l y=0 := by rwa [←map_add,xy]
    rcases bit (l x) with ex|ex <;> rcases bit (l y) with ey|ey <;> simp_all
  obtain ⟨t,ht,t₁⟩ : ∃ t∈A, l x+l t=1 := by
    by_cases h : l x+l a=1
    · exact ⟨a,ha,h⟩
    · refine ⟨d,hd,?_⟩
      rcases bit (l x) with ex|ex <;> rcases bit (l a) with ea|ea <;> rcases bit (l d) with ed|ed <;> simp_all
  have xx : x+t ∈ off l S := (mem_off ..).2 ⟨root ▸ add_mem_add hx ht,by rwa [map_add]⟩
  have yy : y+t ∈ off l S := (mem_off ..).2 ⟨root ▸ add_mem_add hy ht,by rwa [map_add,←same]⟩
  exact mem_add.mpr ⟨_,xx,_,yy,by rw [add_add_add_comm,ZModModule.add_self,add_zero,xy]⟩

theorem form_recognition (l : G →ₗ[F] F) (S : Finset G) (full : plane l ⊆ S) :
    (∃ A : Finset G, A+A=S) ↔ off l S = ∅ ∨ off l S + off l S = plane l := by
  classical
  constructor
  · rintro ⟨A,root⟩
    by_cases empty : off l S=∅
    · exact Or.inl empty
    · exact Or.inr (root_necessity l S A full root (nonempty_iff_ne_empty.mpr empty))
  · rintro (empty|square)
    · have eq : S=plane l := by
        apply Subset.antisymm _ full
        intro x hx
        rcases bit (l x) with h|h
        · exact (mem_plane ..).2 h
        · exact False.elim (by simpa [empty] using (mem_off l S x).2 ⟨hx,h⟩)
      refine ⟨plane l,?_⟩
      rw [eq]
      apply Subset.antisymm
      · intro z hz
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
        simp_all [mem_plane,map_add]
      · intro z hz
        exact mem_add.mpr ⟨0,by simp [mem_plane],z,hz,zero_add _⟩
    · refine ⟨insert 0 (off l S),?_⟩
      ext z
      have base : (0:G) ∈ S := full ((mem_plane ..).2 (map_zero l))
      constructor
      · intro hz
        obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
        · simpa using base
        · simpa using ((mem_off ..).1 hy).1
        · simpa using ((mem_off ..).1 hx).1
        · exact full (square ▸ add_mem_add hx hy)
      · intro hz
        rcases bit (l z) with h|h
        · obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp (square.symm ▸ (mem_plane l z).2 h)
          exact mem_add.mpr ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,eq⟩
        · exact mem_add.mpr ⟨0,mem_insert_self ..,z,mem_insert_of_mem ((mem_off ..).2 ⟨hz,h⟩),zero_add _⟩
end Green51HyperplaneForms

#print axioms Green51HyperplaneForms.F
#print axioms Green51HyperplaneForms.plane
#print axioms Green51HyperplaneForms.off
#print axioms Green51HyperplaneForms.bit
#print axioms Green51HyperplaneForms.mem_plane
#print axioms Green51HyperplaneForms.mem_off
#print axioms Green51HyperplaneForms.off_square
#print axioms Green51HyperplaneForms.root_necessity
#print axioms Green51HyperplaneForms.form_recognition
