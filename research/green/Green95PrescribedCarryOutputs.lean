import Green95ConsecutivePalindromes
import Green95CarryPathGrowth

/-! A finite upper bound on the number of distinct outputs for a prescribed full carry vector. -/

open Finset Green95CanonicalPalindromeDigits Green95IntegerColumnCarries Green95PalindromicDigitPairs
open Green95MirrorPathColumns Green95CarryPathBudgets Green95CarryPathConstraints
open Green95CarryWordEnumeration Green95ConsecutivePalindromes Green95CarryPathGrowth

namespace Green95PrescribedCarryOutputs

def outputs (g n : ℕ) (c : ℕ → Bool) : Set ℕ :=
  {s | ∃ a b, Realizes g n c a b ∧ a+b = s}

def decode (g n : ℕ) (t : List ℕ) :=
  longValue g n (fun i => t[i]?.getD 0) + shortValue g n (fun i => t[i]?.getD 0)

theorem flags_word {g n a b : ℕ} (hg : 1 < g) {c : ℕ → Bool} (h : Realizes g (n+1) c a b) :
    digits (n+1) (extract g a b) ∈ words g (flags n (fun j => c (column (n+1) j))) := by
  rw [word_iff]
  refine ⟨extract_lt (by omega) .., fun j hj => ⟨extract_lt (by omega) .., ?_⟩⟩
  let i := column (n+1) j
  have hi := edge_lt (show j+1 < n+1 by omega)
  have hil : i < n+1 := by dsimp [i]; omega
  have his : i < n+1-1 := by dsimp [i]; omega
  have he := raw_constraint (a := a) (b := b) (i := i) hg
  rw [h.2 i hil, ← extract_long hg h.1 hil, ← extract_short hg h.1 his] at he
  exact (index_edge (show j+1 < n+1 by omega) (fun d => reflect g (c i) (extract g a b d))) ▸ he

theorem decode_word {g n a b : ℕ} (hg : 1 < g) (h : Valid g n a b) :
    decode g n (digits n (extract g a b)) = a+b := by
  have he (i : ℕ) (hi : i<n) : (digits n (extract g a b))[i]?.getD 0 = extract g a b i := by
    simp [digits, hi]
  have hL : longValue g n (fun i => (digits n (extract g a b))[i]?.getD 0) =
      longValue g n (extract g a b) := by
    unfold longValue vector
    congr 1
    apply congrArg List.ofFn
    funext j
    exact he _ (long_lt j.isLt)
  have hS : shortValue g n (fun i => (digits n (extract g a b))[i]?.getD 0) =
      shortValue g n (extract g a b) := by
    unfold shortValue vector
    congr 1
    apply congrArg List.ofFn
    funext j
    exact he _ (short_lt (by have := j.isLt; omega))
  rw [decode, hL, hS, (recover hg h).1, (recover hg h).2]

theorem contained {g : ℕ} (hg : 1 < g) (n : ℕ) (c : ℕ → Bool) :
    outputs g (n+1) c ⊆ ↑((words g (flags n (fun j => c (column (n+1) j)))).image
      (decode g (n+1))) := by
  rintro _ ⟨a,b,h,rfl⟩
  exact mem_image.mpr ⟨_, flags_word hg h, decode_word hg h.1⟩

theorem fixed_bound {g : ℕ} (hg : 1 < g) (n : ℕ) (c : ℕ → Bool) :
    (outputs g (n+1) c).ncard ≤ total g n := by
  let bs := flags n (fun j => c (column (n+1) j))
  calc
    _ ≤ (((words g bs).image (decode g (n+1)) : Finset ℕ) : Set ℕ).ncard :=
      Set.ncard_le_ncard (contained hg n c) (Finset.finite_toSet _)
    _ ≤ (words g bs).card := by rw [Set.ncard_coe_finset]; exact card_image_le
    _ = _ := card_words g bs
    _ ≤ _ := by simpa [total, bs, flags] using total_le g bs

end Green95PrescribedCarryOutputs
