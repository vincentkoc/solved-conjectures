import SolitaryOpenPairParity
import SolitaryClosedPairs

/-! The separated prefix criterion for the two finite Euler products. -/
open Finset
namespace SolitaryNumber.ClubHeight

def Initial (E S : Finset ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ E, y ≤ x → y ∈ S

theorem prefix_data {A B : ℕ} {L S : Finset ℕ} {q : ℕ → ℕ}
    (base : ∀ p ∈ L, 1 < p) (larger : ∀ p ∈ L, p < q p)
    (sub : S ⊆ L ∪ L.image q) (initial : Initial (L ∪ L.image q) S)
    (equal : A*scale S L=B*scale S (L.image q)) :
    let U := S ∩ L
    let V := L.filter fun p => q p ∈ S
    V ⊆ U ∧ S ∩ L.image q=V.image q ∧
      (A : ℚ)*tailProduct U=(B : ℚ)*tailProduct (V.image q) := by
  let U := S ∩ L
  let V := L.filter fun p => q p ∈ S
  have vu : V ⊆ U := by
    intro p hp
    obtain ⟨hl,hs⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨initial _ hs _ (mem_union_left _ hl) (larger p hl).le,hl⟩
  have im : S ∩ L.image q=V.image q := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,hi⟩ := mem_inter.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hs⟩,rfl⟩
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hl,hs⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨hs,mem_image_of_mem _ hl⟩
  have valid : ∀ v ∈ S, 0 < v := by
    intro v hv
    rcases mem_union.mp (sub hv) with h|h
    · exact (base v h).le
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (Nat.zero_le p).trans_lt (larger p hp)
  have er : (A : ℚ)*(scale S L : ℚ)=(B : ℚ)*(scale S (L.image q) : ℚ) := by exact_mod_cast equal
  have nz : (∏ v ∈ S, (v : ℚ)) ≠ 0 := (prod_pos (fun v hv => by exact_mod_cast valid v hv)).ne'
  rw [scale_eq S L valid,scale_eq S (L.image q) valid,im] at er
  have reduced : (A : ℚ)*tailProduct U=(B : ℚ)*tailProduct (V.image q) := by
    apply mul_left_cancel₀ nz
    dsimp only [U]
    linear_combination er
  exact ⟨vu,im,reduced⟩

theorem prefix_ne {A B : ℕ} {L S : Finset ℕ} {q g : ℕ → ℕ} (ha : 0 < A)
    (odd : ∀ p ∈ L, Odd p) (base : ∀ p ∈ L, 1 < p)
    (larger : ∀ p ∈ L, p < q p) (inj : Set.InjOn q L)
    (geom : ∀ p ∈ L, q p-1=(p-1)*g p) (oddq : ∀ p ∈ L, Odd (q p))
    (join : (A : ℚ)*tailProduct L=(B : ℚ)*tailProduct (L.image q))
    (sub : S ⊂ L ∪ L.image q) (initial : Initial (L ∪ L.image q) S) :
    A*scale S L ≠ B*scale S (L.image q) := by
  let U := S ∩ L
  let V := L.filter fun p => q p ∈ S
  have vl : V ⊆ L := filter_subset ..
  have ul : U ⊆ L := inter_subset_right
  intro equal
  obtain ⟨vu,im,reduced⟩ := prefix_data base larger sub.1 initial equal
  change V ⊆ U at vu
  change S ∩ L.image q = V.image q at im
  change (A : ℚ)*tailProduct U=(B : ℚ)*tailProduct (V.image q) at reduced
  by_cases eq : V=U
  · have ne : U ≠ L := by
      intro all
      apply (ne_of_lt sub)
      apply subset_antisymm sub.1
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact (mem_inter.mp (show v ∈ U by rwa [all])).1
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp (show p ∈ V by rwa [eq,all])).2
    rw [eq] at reduced
    exact closed_pair_ne (ssubset_of_subset_of_ne ul ne) ha base larger inj join reduced
  · let W := L\U
    let Z := L\V
    have wz : W ⊂ Z := by
      apply ssubset_of_subset_of_ne
      · exact fun p hp => mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h => (mem_sdiff.mp hp).2 (vu h)⟩
      · intro same
        obtain ⟨p,hp⟩ := sdiff_nonempty_of_card_lt_card (card_lt_card (ssubset_of_subset_of_ne vu eq))
        have hs := mem_sdiff.mp hp
        have hz : p ∈ Z := mem_sdiff.mpr ⟨ul hs.1,hs.2⟩
        have hw : p ∈ W := same ▸ hz
        exact (mem_sdiff.mp hw).2 hs.1
    have remU : L\S=W := by ext; simp [W,U]
    have remV : L.image q\S=Z.image q := by
      ext v
      constructor
      · intro hv
        obtain ⟨hi,hs⟩ := mem_sdiff.mp hv
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun h => hs (mem_filter.mp h).2⟩,rfl⟩
      · intro hv
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        obtain ⟨hl,hn⟩ := mem_sdiff.mp hp
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ hl,fun h => hn (mem_filter.mpr ⟨hl,h⟩)⟩
    have hpos : 0 < (A : ℚ)*tailProduct U :=
      mul_pos (by positivity) (positive_tail (fun p hp => base p (ul hp)))
    rw [split_tail S L,split_tail S (L.image q),im,← mul_assoc,← mul_assoc,← reduced,remU,remV] at join
    have zl : Z ⊆ L := sdiff_subset
    exact unfinished_tail_ne wz (fun p hp => base p (zl hp)) (fun p hp => odd p (zl hp))
      (fun p hp => larger p (zl hp)) (fun p hp => oddq p (zl hp))
      (fun _ h _ h' e => inj (zl h) (zl h') e) (fun p hp => geom p (zl hp))
      (mul_left_cancel₀ hpos.ne' join)

#print axioms SolitaryNumber.ClubHeight.prefix_ne
end SolitaryNumber.ClubHeight
