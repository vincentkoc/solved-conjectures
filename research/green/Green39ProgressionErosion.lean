import Mathlib

/-! # Eroding the dilation of a covering set along a single direction -/

open Finset
open scoped Pointwise

namespace Green39ProgressionErosion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def interval (d : G) (k : ℕ) := (range k).image fun i => i • d
def ends (U : Finset G) (d : G) := U.filter fun x => x+d∉U

private theorem tail {T : Finset G} {d z : G} {k : ℕ} (hz : z∈ends (T+interval d k) d)
    {i : ℕ} (hi : i<k) : z-i • d∈T+interval d k := by
  obtain ⟨zin,next⟩ := mem_filter.mp hz
  obtain ⟨a,ha,y,hy,eq⟩ := mem_add.mp zin
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have jk := mem_range.mp hj
  have top : j+1=k := by
    by_contra! ne
    have lt : j+1<k := by omega
    exact next (mem_add.mpr ⟨a,ha,(j+1) • d,mem_image.mpr ⟨j+1,mem_range.mpr lt,rfl⟩,by rw [succ_nsmul,←add_assoc,eq]⟩)
  have hji : i≤j := by omega
  refine mem_add.mpr ⟨a,ha,(j-i) • d,mem_image.mpr ⟨j-i,mem_range.mpr (by omega),rfl⟩,?_⟩
  apply eq_sub_iff_add_eq.mpr
  rw [add_assoc,←add_nsmul,Nat.sub_add_cancel hji,eq]

def removed (U : Finset G) (d : G) (k : ℕ) : Finset G :=
  ((ends U d) ×ˢ range (k-1)).image fun v => v.1-v.2 • d

def erosion (U : Finset G) (d : G) (k : ℕ) := U \ removed U d k

private theorem separated {T : Finset G} {d x y : G} {k i j : ℕ}
    (hx : x∈ends (T+interval d k) d) (hy : y∈ends (T+interval d k) d)
    (ij : i<j) (jk : j<k) : x-i • d≠y-j • d := by
  intro eq
  apply (mem_filter.mp hx).2
  have gap : j=(j-i-1)+1+i := by omega
  have delta : j • d=(j-i-1) • d+d+i • d := by
    conv_lhs => rw [gap]
    rw [add_nsmul,succ_nsmul]
  have rel : x+d=y-(j-i-1) • d := by
    have h := (sub_eq_sub_iff_add_eq_add.mp eq)
    rw [delta] at h
    apply eq_sub_iff_add_eq.mpr
    apply add_right_cancel (b:=i • d)
    calc
      (x+d+(j-i-1) • d)+i • d = x+((j-i-1) • d+d+i • d) := by abel
      _ = _ := h
  rw [rel]
  exact tail hy (by omega)

theorem count {T : Finset G} (d : G) (k : ℕ) :
    (removed (T+interval d k) d k).card=(ends (T+interval d k) d).card*(k-1) := by
  unfold removed
  rw [card_image_of_injOn,card_product,card_range]
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
  obtain ⟨xc,ic⟩ := mem_product.mp hx
  obtain ⟨yc,jc⟩ := mem_product.mp hy
  have ik := mem_range.mp ic
  have jk := mem_range.mp jc
  change x-i • d=y-j • d at eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (separated xc yc lt (by omega) eq)
  · simpa using eq
  · exact False.elim (separated yc xc gt (by omega) eq.symm)

theorem contained (T : Finset G) (d : G) (k : ℕ) :
    removed (T+interval d k) d k⊆T+interval d k := by
  intro z hz
  obtain ⟨⟨x,i⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hi⟩ := mem_product.mp h
  exact tail hx ((mem_range.mp hi).trans_le (Nat.sub_le ..))

theorem card (T : Finset G) (d : G) (k : ℕ) :
    (erosion (T+interval d k) d k).card+(ends (T+interval d k) d).card*(k-1)=(T+interval d k).card := by
  rw [←count]
  exact card_sdiff_add_card_eq_card (contained T d k)

theorem subset (T : Finset G) (d : G) {k : ℕ} (kp : 0<k) :
    T⊆erosion (T+interval d k) d k := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_add.mpr ⟨x,hx,0,mem_image.mpr ⟨0,mem_range.mpr kp,zero_nsmul ..⟩,add_zero _⟩,?_⟩
  intro hit
  obtain ⟨⟨z,i⟩,h,eq⟩ := mem_image.mp hit
  obtain ⟨hz,hi⟩ := mem_product.mp h
  have ik := mem_range.mp hi
  change z-i • d=x at eq
  apply (mem_filter.mp hz).2
  refine mem_add.mpr ⟨x,hx,(i+1) • d,mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [←eq,succ_nsmul]
  abel

#print axioms count
#print axioms card
#print axioms subset

end Green39ProgressionErosion
