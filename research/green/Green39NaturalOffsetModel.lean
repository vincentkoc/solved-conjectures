import Green39CyclicWindowCharts

/-! # One heavy-bin pattern controls all source windows of an adaptive cover -/

open Finset Green39LightOffsetIncidence Green39HeavyOffsetShadow Green39DisjointSparseWindows
open Green39CyclicWindowCharts
open scoped Classical Pointwise

namespace Green39NaturalOffsetModel

def freeOffsets (m w : ℕ) (H : Finset ℕ) := range (m+w-1) \ H.biUnion (region m w)

def allowed (p z m w : ℕ) (H : Finset ℕ) :=
  (freeOffsets m w H).image (address p z)

theorem contained (p z m w : ℕ) (H : Finset ℕ) :
    allowed p z m w H ⊆ window p z (m+w-1) :=
  image_subset_image sdiff_subset

theorem population {p z m w : ℕ} [NeZero p] (room : z+(m+w-1) ≤ p) (H : Finset ℕ) :
    m+w-1-H.card*(2*w) ≤ (allowed p z m w H).card := by
  have f : freeOffsets m w H ⊆ range (m+w-1) := sdiff_subset
  rw [allowed,card_image_of_injOn ((inj room).mono f)]
  have left := le_card_sdiff (t:=range (m+w-1)) (s:=H.biUnion (region m w))
  rw [card_range] at left
  exact (Nat.sub_le_sub_left (total_shadow m w H) _).trans left

theorem necessary {p z m w r : ℕ} [NeZero p] (wp : 0 < w) (rp : 0 < r)
    (room : z+(m+w-1) ≤ p) (A : Finset (ZMod p)) (T : Finset ℕ)
    (sub : T ⊆ range m) (cover : A+T.image (Nat.cast : ℕ → ZMod p)=univ) :
    let H := heavy (range (m/w+2)) (bin w) T r w
    ¬(A∩window p z (m+w-1) ⊆ allowed p z m w H ∧ (A∩window p z (m+w-1)).card ≤ r) := by
  intro H h
  let B := sample z (m+w-1) A
  have inside : B ⊆ range (m+w-1) := filter_subset ..
  have few : B.card ≤ r := (sample_size room A).le.trans h.2
  have safe : Disjoint B (H.biUnion (region m w)) := by
    apply disjoint_left.mpr
    intro a ha bad
    have eq : address p z a ∈ A∩window p z (m+w-1) := by
      rw [←image_sample]
      exact mem_image.mpr ⟨a,ha,rfl⟩
    obtain ⟨t,ht,ident⟩ := mem_image.mp (h.1 eq)
    have ne := (mem_sdiff.mp ht).2
    have same := inj room (mem_sdiff.mp ht).1 (inside ha) ident
    exact ne (same ▸ bad)
  obtain ⟨y,hy,no⟩ := missed wp rp B T inside few safe
  obtain ⟨a,ha,t,ht,eq⟩ := rectify (z:=z) sub cover hy
  exact no a ha t ht eq

theorem lift_template {p m : ℕ} [NeZero p] (short : m ≤ p) (T : Finset (ZMod p))
    (sub : T ⊆ Green39DirectedGapMarks.progression 1 m) :
    ∃ U ⊆ range m, U.card=T.card ∧ U.image (Nat.cast : ℕ → ZMod p)=T := by
  let U := T.image ZMod.val
  have f : U ⊆ range m := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub ht)
    change _ ∈ range m
    simp only [one_mul]
    rw [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le short)]
    exact hj
  refine ⟨U,f,card_image_of_injective T (ZMod.val_injective p),?_⟩
  dsimp [U]
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,eq⟩
    rw [ZMod.natCast_zmod_val] at eq
    exact eq ▸ ht
  · intro hz
    exact ⟨z.val,⟨z,hz,rfl⟩,ZMod.natCast_zmod_val z⟩

#print axioms contained
#print axioms population
#print axioms necessary
#print axioms lift_template

end Green39NaturalOffsetModel
