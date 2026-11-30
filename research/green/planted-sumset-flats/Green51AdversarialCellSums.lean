import Green51MarkedCellPairs
import Green51SingletonRowCoupons

/-! # Counting additional target sums after inserting points chosen from the entire sample -/

open scoped Pointwise

open Finset Green51UniformSliceFlatLaw Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

noncomputable def extra_letters (c : Y) (f : I→L→Y) (R : Finset (I×L)) :=
  R.biUnion fun z => ((marked c (f z.1)).image (fun x => z.2+x)) ∪ (R.image (fun y => z.2+y.2))

theorem extra_card (c : Y) (f : I→L→Y) (R : Finset (I×L)) (r : ℕ)
    (maxi : ∀ i, (marked c (f i)).card ≤ r) :
    (extra_letters c f R).card ≤ R.card*(r+R.card) := by
  calc _ ≤ ∑ z∈R, (((marked c (f z.1)).image (fun x => z.2+x)) ∪ (R.image (fun y => z.2+y.2))).card := card_biUnion_le
       _ ≤ ∑ _z∈R, (r+R.card) := sum_le_sum fun z _ =>
         (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (maxi z.1)) card_image_le)
       _ = _ := by simp

theorem observed_count {A M : Type*} [DecidableEq M] (g : A→Finset M) (T : Finset M) (f : I→A) :
    ((T.image some)∩observed_marks g f).card=(T.filter fun z => some z∈observed_marks g f).card := by
  classical
  have eq : (T.image some)∩observed_marks g f=(T.filter fun z => some z∈observed_marks g f).image some := by
    ext z
    constructor
    · intro hz
      obtain ⟨mem,hit⟩ := mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hit⟩,rfl⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩,(mem_filter.mp hx).2⟩
  rw [eq,card_image_of_injective _ (Option.some_injective M)]

theorem almost_marked {A M : Type*} [Fintype A] [DecidableEq M] (g : A→Finset M) (T X : Finset M) (f : I→A)
    {r v : ℕ} (cover : T⊆X ∪ univ.biUnion fun i => g (f i))
    (maxi : ∀ i,(g (f i)).card ≤ v) (heavy : (multiple_sites g f).card ≤ r) :
    T.card ≤ ((T.image some)∩observed_marks g f).card + X.card+r*v := by
  classical
  let W := T.filter fun z => some z∉observed_marks g f
  have sub : W ⊆ X ∪ (multiple_sites g f).biUnion (fun i => g (f i)) := by
    intro z hz
    obtain ⟨hzT,miss⟩ := mem_filter.mp hz
    rcases mem_union.mp (cover hzT) with h | h
    · exact mem_union_left _ h
    obtain ⟨i,_,seen⟩ := mem_biUnion.mp h
    by_cases multi : 1<(g (f i)).card
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,multi⟩,seen⟩)
    exact (miss (mem_image.mpr ⟨i,mem_univ _,mark_only seen (le_of_not_gt multi)⟩)).elim
  have b : ((multiple_sites g f).biUnion fun i => g (f i)).card ≤ r*v := calc
    _ ≤ ∑ i∈multiple_sites g f, (g (f i)).card := card_biUnion_le
    _ ≤ ∑ _i∈multiple_sites g f,v := sum_le_sum fun i _ => maxi i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right v heavy
  have small := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left b _))
  have mass := card_filter_add_card_filter_not (s:=T) (p:=fun z => some z∈observed_marks g f)
  rw [observed_count]
  dsimp only [W] at small
  omega

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.extra_letters
#print axioms Green51PlantedSumsetFlats.extra_card
#print axioms Green51PlantedSumsetFlats.observed_count
#print axioms Green51PlantedSumsetFlats.almost_marked
