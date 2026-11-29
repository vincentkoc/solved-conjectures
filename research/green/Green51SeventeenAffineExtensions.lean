import Green51SeventeenNoTens

/-! # Twelve affine-avoiding extensions of every seventeen-point set -/

open Finset Green50Downsets Green51TenDimensions Green51ShortenedCompletions Green51ExtensionFibres
open Green51SeventeenSpectrum
namespace Green51ElevenDeletions
local notation "F" => ZMod 2
local notation "V" => Cube 11

noncomputable def good (A : Finset V) := (holes A).filter (fun x => sixteens (insert x A)=∅)

theorem good_iff {A : Finset V} (size : A.card=17) (x : V) :
    x∈good A ↔ x∉A ∧ ¬∃ p,FlatAt (insert x A) p := by
  classical
  simp only [good,holes,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨fresh,lin⟩,no⟩
    exact ⟨fresh,(affine_test _ (by rw [card_insert_of_notMem fresh,size];decide)).mpr ⟨lin,no⟩⟩
  · rintro ⟨fresh,h⟩
    have info := (affine_test _ (by rw [card_insert_of_notMem fresh,size];decide)).mp h
    exact ⟨⟨fresh,info.1⟩,info.2⟩

theorem twelve {A : Finset V} (size : A.card=17) (avoid : ¬∃p,FlatAt A p) :
    (good A).card=12 := by
  classical
  have old := (affine_test A (by omega)).mp avoid
  have ht := no_tens size avoid
  have h := extensions size old.1
  have c := completion_number size old.1
  simp only [old.2,ht,Finset.not_nonempty_empty,if_false] at h c
  have flags := completion_flags A
  rw [c,size] at flags
  have each (x : V) (hx : x∈holes A) :
      (completions (insert x A)).card + (if sixteens (insert x A)=∅ then 1 else 0)=2 := by
    obtain ⟨fresh,lin⟩ := (mem_filter.mp hx).2
    have sz : (insert x A).card=18 := by rw [card_insert_of_notMem fresh,size]
    have ct := completion_count (by omega : 18≤(insert x A).card) (by omega) lin
    have le := (extension_counts (by omega : 18≤(insert x A).card) (by omega) lin).2 sz
    rw [if_pos sz] at ct
    by_cases no : sixteens (insert x A)=∅
    · simp only [no,card_empty,add_zero] at ct
      rw [ct,if_pos no]
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr no)
      rw [if_neg no,add_zero];omega
  have bound : (∑ x∈holes A,(completions (insert x A)).card)+(good A).card=(holes A).card*2 := by
    calc
      _ = ∑ x∈holes A,((completions (insert x A)).card+(if sixteens (insert x A)=∅ then 1 else 0)) := by
        rw [sum_add_distrib,sum_boole];rfl
      _ = ∑ _x∈holes A,(2:ℕ) := sum_congr rfl each
      _ = _ := by simp
  omega

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.twelve
