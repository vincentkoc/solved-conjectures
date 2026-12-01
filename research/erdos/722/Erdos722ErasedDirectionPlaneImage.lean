import Erdos722ErasedDirectionCoordinates

/-! Even in a larger target, the restricted tests force the image of
every adapted source plane into the target flat spanned by its axes. -/
namespace Erdos722.ErasedDirections
open Set SublinePencils
variable {K L : Type*} [Field K] [Field L]

def mapsOtherDirections (E : Subfield K) (F : Subfield L) (f : K → L) (d : K) : Prop :=
  ∀ a b,b-a∉axis E 0 d → f '' line E a b=line F (f a) (f b)

theorem flat_closed (F : Subfield L) (x u v : L) {a b : L}
    (ha : a∈flat F x u v) (hb : b∈flat F x u v) : line F a b⊆flat F x u v := by
  rintro z ⟨c,rfl⟩
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨k,l,rfl⟩ := hb
  refine ⟨i+c*(k-i),j+c*(l-j),?_⟩
  push_cast
  ring

def chartFlat (E : Subfield K) (F : Subfield L) (f : K → L) (x d w : K) :=
  let g := coord E x d w
  flat F (f x) (f (g 1 0)-f x) (f (g 0 1)-f x)

theorem plane_image_subset (E : Subfield K) (F : Subfield L) (f : K → L) (x d w : K)
    (out : w∉axis E 0 d) (test : mapsOtherDirections E F f d) (c : E) (c0 : c≠0) (c1 : c≠1)
    (i j : E) : f (coord E x d w i j)∈chartFlat E F f x d w := by
  let g := coord E x d w
  let P (i j : E) := f (g i j)∈chartFlat E F f x d w
  have zero : g 0 0=x := by simp [g,coord]
  have step {i j a b : E} (hi : P i j) (ha : P a b) (dif : i+j≠a+b) (t : E) :
      P (i+t*(a-i)) (j+t*(b-j)) := by
    apply flat_closed F _ _ _ hi ha
    rw [←test (g i j) (g a b) (fun h ↦ dif ((coord_direction E x d w out i j a b).mp h))]
    exact ⟨_,⟨t,coord_secant E x d w i j a b t⟩,rfl⟩
  have origin : P 0 0 := by
    change f (g 0 0)∈flat F _ _ _
    rw [zero]
    exact ⟨0,0,by simp⟩
  have px : P 1 0 := ⟨1,0,by simp [g]⟩
  have py : P 0 1 := ⟨0,1,by simp [g]⟩
  apply good_secants_fill c c0 c1 P _ _ step i j
  · intro a
    simpa only [sub_zero,mul_one,mul_zero,zero_add] using step origin px (by simp) a
  · intro a
    simpa only [sub_zero,mul_one,mul_zero,zero_add] using step origin py (by simp) a

#print axioms mapsOtherDirections
#print axioms flat_closed
#print axioms chartFlat
#print axioms plane_image_subset
end Erdos722.ErasedDirections
