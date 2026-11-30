import Green51SparseCouponTail
import Green51SparseCosetOccupancy

/-! # Covering a target by independent blocks with few multiple hits -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {A I L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

noncomputable def mark_label (g : A→Finset L) (a : A) : Option L :=
  if h : (g a).Nonempty then some h.choose else none

theorem mark_only {g : A→Finset L} {a : A} {x : L} (hx : x∈g a) (small : (g a).card≤1) :
    mark_label g a=some x := by
  have h : (g a).Nonempty := ⟨x,hx⟩
  rw [mark_label,dif_pos h]
  exact congrArg some (card_le_one.mp small _ h.choose_spec _ hx)

noncomputable def observed_marks (g : A→Finset L) (f : I→A) : Finset (Option L) :=
  univ.image fun i => mark_label g (f i)

noncomputable def multiple_sites (g : A→Finset L) (f : I→A) : Finset I :=
  univ.filter fun i => 1<(g (f i)).card

theorem few_missing (g : A→Finset L) (f : I→A) (T : Finset L) (a b : ℕ)
    (cover : T⊆univ.biUnion fun i => g (f i)) (maxima : ∀ i, (g (f i)).card≤b)
    (few : (multiple_sites g f).card≤a) :
    (T.filter fun z => some z∉observed_marks g f).card≤a*b := by
  classical
  have sub : (T.filter fun z => some z∉observed_marks g f) ⊆ (multiple_sites g f).biUnion fun i => g (f i) := by
    intro z hz
    obtain ⟨inT,miss⟩ := mem_filter.mp hz
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp (cover inT)
    by_cases multi : 1<(g (f i)).card
    · exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,multi⟩,hit⟩
    · exact (miss (mem_image.mpr ⟨i,mem_univ _,mark_only hit (le_of_not_gt multi)⟩)).elim
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ multiple_sites g f, (g (f i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ multiple_sites g f, b := sum_le_sum fun i _ => maxima i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right b few

theorem covered_subfamily (g : A→Finset L) (f : I→A) (T : Finset L) (a b t : ℕ)
    (cover : T⊆univ.biUnion fun i => g (f i)) (maxima : ∀ i, (g (f i)).card≤b)
    (few : (multiple_sites g f).card≤a) (room : a*b+t≤T.card) :
    ∃ S∈T.powersetCard t, f∈hits I (mark_label g) (S.image some) := by
  classical
  let ok := fun z : L => some z∈observed_marks g f
  have le := few_missing g f T a b cover maxima few
  have eq := card_filter_add_card_filter_not (s:=T) (p:=ok)
  have enough : t≤(T.filter ok).card := by dsimp [ok] at eq ⊢;omega
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq enough
  refine ⟨S,mem_powersetCard.mpr ⟨sub.trans (filter_subset ..),sz⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp (sub hy)).2

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.mark_label
#print axioms Green51RectangularGraphFlats.mark_only
#print axioms Green51RectangularGraphFlats.observed_marks
#print axioms Green51RectangularGraphFlats.multiple_sites
#print axioms Green51RectangularGraphFlats.few_missing
#print axioms Green51RectangularGraphFlats.covered_subfamily
