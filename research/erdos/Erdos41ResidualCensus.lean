import Erdos41NonuniformDigitBound

/-! An intrinsic census of different branching continuation sets, with
exact equality at every binary digit length. -/

open Finset Erdos41 Erdos41RadixCompletions Erdos41BranchingPrefixes
  Erdos41NonuniformDigitBound
namespace Erdos41ResidualCensus

def profiles (S : Finset ℕ) (M b : ℕ) := (branching S M b).image (completions S M)

theorem distinct {A : Set ℕ} (h : NtupleCondition A 2) {S : Finset ℕ} (sub : (S:Set ℕ) ⊆ A)
    {M : ℕ} (mp : 0 < M) (b : ℕ) : (profiles S M b).card = (branching S M b).card := by
  apply card_image_of_injOn
  intro p ph q qh e
  exact shared_completion h sub (prefix_lt mp (mem_filter.mp ph).1)
    (prefix_lt mp (mem_filter.mp qh).1) e ((mem_filter.mp ph).2.trans_le degree_le_completions)

theorem child_exists {S : Finset ℕ} {M p : ℕ} (h : p ∈ prefixes S M) (b : ℕ) :
    (children S M b p).Nonempty := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact ⟨v%(M*b),mem_filter.mpr ⟨mem_image_of_mem _ hv,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right M b)⟩⟩

theorem binary_layer (S : Finset ℕ) {M : ℕ} (mp : 0 < M) :
    (prefixes S (M*2)).card = (prefixes S M).card + (branching S M 2).card := by
  calc
    _ = ∑ p ∈ prefixes S M, (children S M 2 p).card := card_eq_sum_card_fiberwise (fun _ h => parent h)
    _ = ∑ p ∈ prefixes S M, (1 + if 1 < (children S M 2 p).card then 1 else 0) := by
      apply sum_congr rfl
      intro p ph
      have two := degree_le (S:=S) (p:=p) mp (by decide : 0<2)
      have one := card_pos.mpr (child_exists ph 2)
      split_ifs <;> omega
    _ = _ := by rw [sum_add_distrib,←sum_filter];simp [branching]

theorem binary_census {A : Set ℕ} (h : NtupleCondition A 2) {S : Finset ℕ} (sub : (S:Set ℕ) ⊆ A)
    (L : ℕ) : (prefixes S (2^L)).card =
      (prefixes S 1).card + ∑ j ∈ range L, (profiles S (2^j) 2).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ,binary_layer _ (by positivity),ih,sum_range_succ,distinct h sub (by positivity)]
    omega

theorem positive_window {A : Set ℕ} (h : NtupleCondition A 2) {S : Finset ℕ}
    (sub : (S:Set ℕ) ⊆ A) (ne : S.Nonempty) {L : ℕ} (sz : ∀ x ∈ S, x < 2^L) :
    S.card = 1 + ∑ j ∈ range L, (profiles S (2^j) 2).card := by
  have full : prefixes S (2^L) = S := by
    unfold prefixes
    convert Finset.image_id (s:=S) using 1
    exact image_congr (fun x hx => Nat.mod_eq_of_lt (sz x hx))
  have first : prefixes S 1 = {0} := by
    obtain ⟨v,hv⟩ := ne
    ext p
    simp only [prefixes,mem_image,mem_singleton]
    constructor
    · rintro ⟨x,_,rfl⟩;exact Nat.mod_one x
    · rintro rfl;exact ⟨v,hv,Nat.mod_one v⟩
  simpa only [full,first,card_singleton] using binary_census h sub L

end Erdos41ResidualCensus
