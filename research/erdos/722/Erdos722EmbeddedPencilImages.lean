import Erdos722SecantClosedSupports
import Erdos722AffinePencilBlocks

/-! The affine image of an injective map taking the full source pencil
at infinity into a target pencil contains every target secant of its points. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Finset SublinePencils
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

def mapsPencil (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (u : OnePoint K ↪ OnePoint L) (t : OnePoint K) : Prop :=
  ∀ B∈design E,t∈B → B.map u∈design F

def affineImage (u : OnePoint K ↪ OnePoint L) : Set L :=
  {x | (↑x : OnePoint L)∈Set.range u}

theorem full_pencil_secants (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    {u : OnePoint K ↪ OnePoint L} (hi : u ∞=∞) (hu : mapsPencil E F u ∞) :
    secantClosed F (affineImage u) := by
  classical
  intro x hx y hy z hz
  by_cases eq : x=y
  · subst y
    obtain ⟨a,ha⟩ := hz
    rw [show z=x by simpa only [sub_self,mul_zero,add_zero] using ha]
    exact hx
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  cases a with
  | infty => simp [hi] at ha
  | coe a =>
    cases b with
    | infty => simp [hi] at hb
    | coe b =>
      have ab : a≠b := fun h ↦ eq (coe_eq_coe.mp (ha.symm.trans (h ▸ hb)))
      obtain ⟨A,hA,ai,am⟩ := affine_block E ab
      obtain ⟨B,hB,bi,bm⟩ := affine_block F eq
      have image_eq := pencil_unique F eq (hu A hA ai) hB (hi ▸ (mem_map' u).mpr ai)
        (ha ▸ (mem_map' u).mpr ((am a).mpr (⟨0,by simp⟩)))
        (hb ▸ (mem_map' u).mpr ((am b).mpr (⟨1,by simp⟩))) bi
        ((bm x).mpr (⟨0,by simp⟩)) ((bm y).mpr (⟨1,by simp⟩))
      obtain ⟨p,_,hp⟩ := mem_map.mp (image_eq.symm ▸ (bm z).mpr hz : (↑z : OnePoint L)∈A.map u)
      exact ⟨p,hp⟩

#print axioms mapsPencil
#print axioms affineImage
#print axioms full_pencil_secants
end Erdos722.SublineEmbeddings
