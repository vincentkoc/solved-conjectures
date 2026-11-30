import Green39DirectedGapMarks
import Green39AffineSliceExtensions

/-! # Either end of a punctured interval gives the same depth law -/

open Finset Green39DirectedGapMarks Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39ReflectedGapDepth

variable {p : ℕ}

def mirror (v : ZMod p) (S : Finset (ZMod p)) := S.image (v - ·)

theorem membership (S : Finset (ZMod p)) (v x : ZMod p) : x∈mirror v S ↔ v-x∈S := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,sub_sub_cancel ..⟩

theorem twice (S : Finset (ZMod p)) (v : ZMod p) : mirror v (mirror v S)=S := by
  ext x
  simp only [membership,sub_sub_cancel]

theorem full [NeZero p] (A S : Finset (ZMod p)) (v : ZMod p) :
    mirror 0 A + mirror v S=univ ↔ A+S=univ := by
  have image (x : ZMod p) : x∈mirror 0 A + mirror v S ↔ v-x∈A+S := by
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
      exact mem_add.mpr ⟨0-a,(membership ..).mp ha,v-b,(membership ..).mp hb,by abel⟩
    · intro h
      obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp h
      exact mem_add.mpr ⟨0-a,(membership ..).mpr (by simpa using ha),
        v-b,(membership ..).mpr (by simpa using hb),by linear_combination -eq⟩
  rw [eq_univ_iff_forall,eq_univ_iff_forall]
  constructor
  · intro h x
    simpa using (image (v-x)).mp (h _)
  · exact fun h x => (image x).mpr (h _)

theorem puncture {m t : ℕ} (inside : t < m) :
    mirror ((m-1:ℕ):ZMod p) ((progression 1 m).erase (t:ZMod p)) =
      (progression 1 m).erase ((m-1-t:ℕ):ZMod p) := by
  let v : ZMod p := (m-1:ℕ)
  have maps {x : ZMod p} (hx : x∈progression 1 m) : v-x∈progression 1 m := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have lt := mem_range.mp hj
    refine mem_image.mpr ⟨m-1-j,mem_range.mpr (by omega),?_⟩
    simp [v,Nat.cast_sub (by omega : j ≤ m-1)]
  have stable : mirror v (progression 1 m)=progression 1 m := by
    ext x
    rw [membership]
    exact ⟨fun h => by simpa using maps h, maps⟩
  change ((progression 1 m).erase (t:ZMod p)).image (v-·) = _
  rw [image_erase (sub_right_injective (b:=v))]
  change (mirror v (progression 1 m)).erase _ = _
  rw [stable]
  simp [v,Nat.cast_sub (by omega : t ≤ m-1)]

theorem slice [NeZero p] (k : ℕ) {m t : ℕ} (inside : t < m) :
    (good (fun A : Finset (ZMod p) => A+(progression 1 m).erase (t:ZMod p)=univ) k).card =
      (good (fun A : Finset (ZMod p) => A+(progression 1 m).erase ((m-1-t:ℕ):ZMod p)=univ) k).card := by
  let v : ZMod p := (m-1:ℕ)
  have law (A : Finset (ZMod p)) := full A ((progression 1 m).erase (t:ZMod p)) v
  simp only [show mirror v ((progression 1 m).erase (t:ZMod p)) = _ from puncture inside] at law
  have card0 (A : Finset (ZMod p)) : (mirror 0 A).card=A.card := card_image_of_injective _ (sub_right_injective (b:=0))
  apply card_bij (fun A _ => mirror 0 A)
  · intro A h
    exact mem_good.mpr ⟨(card0 A).trans (mem_good.mp h).1,(law A).mpr (mem_good.mp h).2⟩
  · intro A h B h' eq
    simpa only [twice] using congrArg (mirror 0) eq
  · intro A h
    refine ⟨mirror 0 A,mem_good.mpr ⟨(card0 A).trans (mem_good.mp h).1,(law _).mp ?_⟩,twice A 0⟩
    simpa only [twice] using (mem_good.mp h).2

#print axioms full
#print axioms puncture
#print axioms slice

end Green39ReflectedGapDepth
