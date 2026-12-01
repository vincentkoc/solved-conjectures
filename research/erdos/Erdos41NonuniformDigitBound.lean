import Erdos41BranchingPrefixes
import Erdos41DigitCutStates

/-! A finite cardinal bound for a Sidon set recognized by a deterministic
digit program. The count uses the states reached at each individual cut. -/

open Finset Erdos41 Erdos41RadixCompletions Erdos41BranchingPrefixes Erdos41DigitCutStates
namespace Erdos41NonuniformDigitBound

open scoped Classical in
noncomputable def windowSet (A : Set ℕ) (b L : ℕ) := (range (b^L)).filter (fun x => x ∈ A)

@[simp] theorem mem_window {A : Set ℕ} {b L x : ℕ} : x ∈ windowSet A b L ↔ x < b^L ∧ x ∈ A := by
  classical
  simp [windowSet]

theorem cut_mem {A : Set ℕ} {Q : Type*} {b L : ℕ} (bp : 0 < b)
    {step : ℕ → Q → ℕ → Q} {start : Q} {accept : Q → Prop}
    (recog : Recognizes A b L step start accept) {j : ℕ} (hj : j ≤ L)
    {p : ℕ} (hp : p < b^j) (t : ℕ) :
    t ∈ completions (windowSet A b L) (b^j) p ↔
      t < b^(L-j) ∧ accept (readDigits b step (L-j) j (readDigits b step j 0 start p) t) := by
  have div : (p+b^j*t) / b^j = t := by
    rw [Nat.add_mul_div_left _ _ (pow_pos bp j),Nat.div_eq_of_lt hp,zero_add]
  have lt : p+b^j*t < b^L ↔ t < b^(L-j) := by
    rw [←div,Nat.div_lt_iff_lt_mul (pow_pos bp j),←pow_add,Nat.sub_add_cancel hj,div]
  have e := cut bp step j (L-j) start hp t
  rw [Nat.add_sub_of_le hj] at e
  rw [mem_completions hp,mem_window]
  constructor
  · rintro ⟨sz,ha⟩
    exact ⟨lt.mp sz,e ▸ (recog _ sz).mp ha⟩
  · rintro ⟨sz,yes⟩
    exact ⟨lt.mpr sz,(recog _ (lt.mpr sz)).mpr (e ▸ yes)⟩

theorem cut_injective {A : Set ℕ} (sidon : NtupleCondition A 2) {Q : Type*} {b L : ℕ}
    (bp : 0 < b) {step : ℕ → Q → ℕ → Q} {start : Q} {accept : Q → Prop}
    (recog : Recognizes A b L step start accept) {j : ℕ} (hj : j ≤ L) :
    (↑(branching (windowSet A b L) (b^j) b) : Set ℕ).InjOn (readDigits b step j 0 start) := by
  intro p ph q qh e
  have hp := prefix_lt (pow_pos bp j) (mem_filter.mp ph).1
  have hq := prefix_lt (pow_pos bp j) (mem_filter.mp qh).1
  have same : completions (windowSet A b L) (b^j) p = completions (windowSet A b L) (b^j) q := by
    ext t
    rw [cut_mem bp recog hj hp,cut_mem bp recog hj hq,e]
  exact shared_completion sidon (fun _ hx => (mem_window.mp hx).2) hp hq same
    ((mem_filter.mp ph).2.trans_le degree_le_completions)

theorem bound {A : Set ℕ} (sidon : NtupleCondition A 2) {Q : Type*} [Fintype Q] {b L : ℕ}
    (bp : 0 < b) {step : ℕ → Q → ℕ → Q} {start : Q} {accept : Q → Prop}
    (recog : Recognizes A b L step start accept) :
    (windowSet A b L).card ≤ 1+(b-1)*L*Fintype.card Q := by
  let S := windowSet A b L
  have full : prefixes S (b^L) = S := by
    unfold prefixes
    convert Finset.image_id (s:=S) using 1
    exact image_congr (fun x hx => Nat.mod_eq_of_lt (mem_window.mp hx).1)
  have est := window S bp L
  rw [full] at est
  have each (j : ℕ) (hj : j ∈ range L) : (branching S (b^j) b).card ≤ Fintype.card Q := by
    exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) (cut_injective sidon bp recog
      (mem_range.mp hj).le)).trans_eq card_univ
  refine est.trans (Nat.add_le_add_left ?_ _)
  calc
    (b-1)*∑ j ∈ range L, (branching S (b^j) b).card ≤
        (b-1)*∑ _j ∈ range L, Fintype.card Q := Nat.mul_le_mul_left _ (sum_le_sum each)
    _ = _ := by simp [Nat.mul_assoc]

end Erdos41NonuniformDigitBound
