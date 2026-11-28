import Erdos722BinaryFlatExtension

/-! # Counting ordered affine frames by successive choices of exterior points -/
namespace Erdos722.BinaryFlats
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

def hull : List (Cube d) → Finset (Cube d)
  | [] => ∅
  | x::l => extend (hull l) x

def frames (W : Finset (Cube d)) : ℕ → Finset (List (Cube d))
  | 0 => W.image (fun x => [x])
  | r+1 => (frames W r).biUnion fun l => (W\hull l).image (fun x => x::l)

private theorem one_hull (x : Cube d) : hull [x]={x} := by simp [hull,extend]

theorem frame_properties {W : Finset (Cube d)} (law : Closed W) {r : ℕ} {l}
    (hit : l∈frames W r) : Closed (hull l) ∧ hull l⊆W ∧ (hull l).card=2^r := by
  induction r generalizing l with
  | zero =>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    rw [one_hull]
    exact ⟨singleton_closed _,singleton_subset_iff.mpr hx,by simp⟩
  | succ r ih =>
    obtain ⟨tail,ht,hmem⟩ := mem_biUnion.mp hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    obtain ⟨hc,sub,size⟩ := ih ht
    obtain ⟨inside,outside⟩ := mem_sdiff.mp hx
    have pos := card_pos.mp (show 0<(hull tail).card by rw [size];positivity)
    refine ⟨extend_closed hc _,extend_subset sub law inside,?_⟩
    rw [hull,extend_card pos hc outside,size,pow_succ,Nat.mul_comm]

/-- Number of ordered affine r-frames in an affine set of m points. -/
def frameNumber (m : ℕ) : ℕ → ℕ
  | 0 => m
  | r+1 => frameNumber m r * (m-2^r)

theorem frame_count {W : Finset (Cube d)} (law : Closed W) (r : ℕ) :
    (frames W r).card=frameNumber W.card r := by
  induction r with
  | zero =>
    rw [frames,card_image_of_injective]
    · rfl
    · intro x y same
      exact (List.cons.inj same).1
  | succ r ih =>
    have dis : ((frames W r : Finset _) : Set _).PairwiseDisjoint
        (fun l => (W\hull l).image (fun x => x::l)) := by
      intro l _ k _ diff
      apply disjoint_left.mpr
      intro q hq hk
      obtain ⟨x,_,rfl⟩ := mem_image.mp hq
      obtain ⟨y,_,eq⟩ := mem_image.mp hk
      exact diff (List.cons.inj eq).2.symm
    have size (l) (hl : l∈frames W r) :
        ((W\hull l).image (fun x => x::l)).card=W.card-2^r := by
      obtain ⟨_,sub,count⟩ := frame_properties law hl
      rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),card_sdiff_of_subset sub,count]
    rw [frames,card_biUnion dis,sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id,ih,frameNumber]

/-- Inside a closed ambient set, precisely the full-space frames with their
whole affine hull inside the ambient set survive. -/
theorem frame_restriction {W : Finset (Cube d)} (law : Closed W) (r : ℕ) :
    frames W r=(frames univ r).filter (fun l => hull l⊆W) := by
  induction r with
  | zero =>
    ext l
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,by simpa only [one_hull,singleton_subset_iff] using hx⟩
    · intro h
      obtain ⟨hu,sub⟩ := mem_filter.mp h
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨x,singleton_subset_iff.mp (one_hull x ▸ sub),rfl⟩
  | succ r ih =>
    ext l
    constructor
    · intro h
      have sub := (frame_properties law h).2.1
      obtain ⟨k,hk,hm⟩ := mem_biUnion.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      rw [ih] at hk
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,(mem_filter.mp hk).1,
        mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,rfl⟩⟩,sub⟩
    · intro h
      obtain ⟨hu,sub⟩ := mem_filter.mp h
      obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      have sk : hull k⊆W := (subset_extend (hull k) x).trans sub
      have xw := sub (mem_extend (hull k) x)
      apply mem_biUnion.mpr
      exact ⟨k,ih ▸ mem_filter.mpr ⟨hk,sk⟩,mem_image.mpr ⟨_,mem_sdiff.mpr ⟨xw,(mem_sdiff.mp hx).2⟩,rfl⟩⟩

#print axioms hull
#print axioms frames
#print axioms frame_properties
#print axioms frameNumber
#print axioms frame_count
#print axioms frame_restriction
end
end Erdos722.BinaryFlats
