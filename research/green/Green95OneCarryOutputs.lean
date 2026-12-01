import Green95OneCarryConstruction
import Green95PrescribedCarryOutputs

/-! The one-carry construction preserves every unrestricted low-triangle suffix as a distinct sum. -/

open Finset Green95IntegerColumnCarries Green95PalindromicDigitPairs Green95MirrorPathColumns
open Green95ConsecutivePalindromes Green95CarryPathConstraints Green95CarryWordEnumeration
open Green95CarryPathBudgets Green95CarryPathGrowth Green95OneCarryConstruction
open Green95PrescribedCarryOutputs

namespace Green95OneCarryOutputs

theorem suffix_length {g i : ℕ} {bs : List Bool} {t : List ℕ} (h : t ∈ suffixes g bs i) :
    t.length = bs.length := by
  induction bs generalizing i t with
  | nil => simpa [suffixes] using congrArg List.length (by simpa [suffixes] using h : t=[])
  | cons b bs ih =>
    obtain ⟨j, _, ht⟩ := mem_biUnion.mp h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    simp [ih hs]

theorem word_length {g : ℕ} {bs : List Bool} {t : List ℕ} (h : t ∈ words g bs) :
    t.length = bs.length+1 := by
  obtain ⟨j, _, ht⟩ := mem_biUnion.mp h
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  simp [suffix_length hs]

def entry (t : List ℕ) (i : ℕ) := t[i]?.getD 0

theorem digits_entry {t : List ℕ} {m : ℕ} (hl : t.length = m) : digits m (entry t) = t := by
  apply List.ext_getElem
  · simpa [digits] using hl.symm
  · intro i _ hi
    simp [digits, entry, List.getElem?_eq_getElem hi]

theorem low_data {g m : ℕ} {t : List ℕ} (h : t ∈ words g (List.replicate m false)) :
    (∀ i < m+1, entry t i < g) ∧ (∀ i, i+1 < m+1 → entry t i + entry t (i+1) < g) := by
  have hl : t.length = m+1 := by simpa using word_length h
  have hw := (word_iff g m (fun _ => false) (entry t)).mp (by rwa [zero_flags, digits_entry hl])
  constructor
  · intro i hi
    cases i with
    | zero => exact hw.1
    | succ i => exact (hw.2 i (by omega)).1
  · intro i hi
    simpa [reflect] using (hw.2 i (by omega)).2

theorem extract_values {g n : ℕ} (hg : 1 < g) {w : ℕ → ℕ} (hw : ∀ j<n, w j < g)
    {j : ℕ} (hj : j < n) :
    extract g (longValue g n w) (shortValue g n w) j = w j := by
  by_cases h : j%2=0
  · simp only [extract, if_pos h, read_long hg hw, if_pos (by omega : j/2<n)]
    congr 1
    simp only [longIndex, Nat.min_def]
    split <;> omega
  · have h' : j/2 < n-1 := by omega
    simp only [extract, if_neg h, read_short hg hw, if_pos h']
    congr 1
    simp only [shortIndex, Nat.min_def]
    split <;> omega

def encoded (g m : ℕ) (t : List ℕ) :=
  longValue g (m+1+4) (extend g (entry t)) + shortValue g (m+1+4) (extend g (entry t))

theorem single_lower {g : ℕ} (hg : 1 < g) (m : ℕ) :
    total g m ≤ (outputs g (m+1+4) singleCarry).ncard := by
  let W := words g (List.replicate m false)
  have hr {t : List ℕ} (h : t ∈ W) := realize hg (Nat.succ_pos m) (low_data h).1 (low_data h).2
  have hx : Set.InjOn (encoded g m) (W : Set (List ℕ)) := by
    intro t ht s hs he
    have h := word_injective hg (by omega) (hr ht) (hr hs) he
    have hwt := fun j (hj : j < m + 1 + 4) => extend_lt hg (low_data ht).1 hj
    have hws := fun j (hj : j < m + 1 + 4) => extend_lt hg (low_data hs).1 hj
    have hlt : t.length = m+1 := by simpa [W] using word_length ht
    have hls : s.length = m+1 := by simpa [W] using word_length hs
    apply List.ext_getElem
    · omega
    · intro i hi hj
      have hi' := h (i+4) (by omega)
      rw [extract_values hg hwt (by omega), extract_values hg hws (by omega)] at hi'
      simpa [extend, entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hi'
  have ht : ((W.image (encoded g m) : Finset ℕ) : Set ℕ) ⊆ outputs g (m+1+4) singleCarry := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact ⟨_, _, hr ht, rfl⟩
  have hf := (Finset.finite_toSet _).subset (contained hg (m+4) singleCarry)
  calc
    total g m = W.card := by simp [W, total, card_words, all_low]
    _ = (((W.image (encoded g m) : Finset ℕ) : Set ℕ)).ncard := by
      rw [Set.ncard_coe_finset, card_image_of_injOn hx]
    _ ≤ _ := Set.ncard_le_ncard ht hf

end Green95OneCarryOutputs
