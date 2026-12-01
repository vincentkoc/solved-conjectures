import Erdos28PaddedDigitRectangles

/-! Reserve some free digit blocks for switching pairs. Varying one
summand on the other free blocks produces distinct sums, each retaining
the full multiplicity supplied by the reserved blocks. -/

open Finset AdditiveCombinatorics Erdos28PaddedDigitRectangles Erdos28ComplementaryDigitSwitches

namespace Erdos28MultipleRichSums

theorem distinct_rich_sums {B t : ℕ} (A : Set ℕ) (P : Fin t → Finset (Fin B))
    (ne : ∀ i,(P i).Nonempty) (accepted : ∀ x,(∀ i,x i∈P i) → number x∈A)
    (K : Finset (Fin t)) (sub : K ⊆ free P) :
    ∃ Z : Finset ℕ,Z.card=2^((free P).card-K.card) ∧
      ∀ z∈Z,z<2*B^t ∧ 2^K.card ≤ sumRep A z := by
  classical
  obtain ⟨x,y,hx,hy,hxy⟩ := differing_words P ne
  let J := free P \ K
  let total := fun T => number (mix T x y)+number y
  have inj : Set.InjOn total (J.powerset : Set (Finset (Fin t))) := by
    intro T hT U hU eq
    exact mix_injective x y J (fun i hi => hxy i (mem_sdiff.mp hi).1) hT hU
      (number_injective (Nat.add_right_cancel eq))
  refine ⟨J.powerset.image total,?_,?_⟩
  · rw [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset sub]
  · intro z hz
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
    have hx' (i : Fin t) : mix T x y i∈P i := by
      by_cases hi : i∈T <;> simp [mix,hi,hx,hy]
    have separated (i : Fin t) (hi : i∈K) : mix T x y i ≠ y i := by
      have hnot : i∉T := fun h => (mem_sdiff.mp (mem_powerset.mp hT h)).2 hi
      simpa only [mix,if_neg hnot] using hxy i (sub hi)
    constructor
    · dsimp [total]
      have := number_lt (mix T x y)
      have := number_lt y
      omega
    · simpa only [total,←number_eq] using
        representation_cube (weight B) (by
          intro a b eq
          exact number_injective (by simpa only [number_eq] using eq))
          A P (fun f h => by simpa only [←number_eq] using accepted f h) (mix T x y) y hx' hy K separated

end Erdos28MultipleRichSums
