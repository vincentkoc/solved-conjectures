import Green65ModularFibres
import Green65ParitySupportBound
import Green65ModularDigitProduct

/-! Exact independence numbers for the Cayley graphs of all nonzero square
residues modulo powers of two. -/

open Finset Green65DyadicFreedom Green65ModularFibres Green65ParitySupportBound Green65ModularDigitProduct

namespace Green65DyadicIndependence

theorem one_parity_bound {n a : ℕ} (two : Extremal (n+2) a)
    {S : Finset ℕ} (bd : S ⊆ range (2^(n+4))) (fr : Free (n+4) S)
    (p : ℕ) (same : ∀ x ∈ S, x%2=p) : S.card ≤ 2*a := by
  let R : Finset ℕ := {p,p+2}
  have small : R.card ≤ 2 := by
    calc
      R.card ≤ ({p+2} : Finset ℕ).card+1 := card_insert_le _ _
      _ = 2 := by simp
  have containsDigit (x : ℕ) (hx : x∈S) : x%4∈R := by
    have ht := same x hx
    simp only [R,mem_insert,mem_singleton]
    omega
  exact (count S R containsDigit (four_cap two bd fr)).trans (Nat.mul_le_mul_right _ small)

theorem three_residue_bound {n b : ℕ} (low : Extremal n b)
    {S : Finset ℕ} (bd : S ⊆ range (2^(n+4))) (fr : Free (n+4) S)
    (sparse : (residues S).card ≤ 3) : S.card ≤ 6*b := by
  let T := residues S
  let R := T ∪ T.image (·+8)
  have containsDigit (x : ℕ) (hx : x∈S) : x%16∈R := by
    have ht : x%8∈T := mem_image_of_mem _ hx
    rcases (show x%16=x%8 ∨ x%16=x%8+8 by omega) with eq|eq
    · rw [eq]
      exact mem_union_left _ ht
    · rw [eq]
      exact mem_union_right _ (mem_image_of_mem _ ht)
  have small : R.card ≤ 6 := by
    have h := card_union_le T (T.image (·+8))
    have v := card_image_le (s:=T) (f:=(·+8))
    change T.card ≤ 3 at sparse
    change (T ∪ T.image (·+8)).card ≤ 6
    omega
  exact ((count S R containsDigit (sixteen_cap low bd fr)).trans (Nat.mul_le_mul_right _ small))

theorem upper_step {n a b : ℕ} (two : Extremal (n+2) a) (low : Extremal n b)
    {S : Finset ℕ} (bd : S ⊆ range (2^(n+4))) (fr : Free (n+4) S) :
    S.card ≤ max (2*a) (6*b) := by
  rcases support_cases fr with sparse|ev|od
  · exact (three_residue_bound low bd fr sparse).trans (le_max_right _ _)
  · exact (one_parity_bound two bd fr 0 ev).trans (le_max_left _ _)
  · exact (one_parity_bound two bd fr 1 od).trans (le_max_left _ _)

def initial : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _+3 => 3

def value (n : ℕ) : ℕ := 6^(n/4)*initial (n%4)

theorem period (n : ℕ) : value (n+4)=6*value n := by
  simp [value,pow_succ]
  ring

theorem interlace (n : ℕ) : 2*value (n+2) ≤ 6*value n := by
  unfold value
  have r := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n%4 <;>
    first
    | (rw [show (n+2)/4=n/4 by omega, show (n+2)%4=2 by omega]; simp [initial]; omega)
    | (rw [show (n+2)/4=n/4 by omega, show (n+2)%4=3 by omega]; simp [initial]; omega)
    | (rw [show (n+2)/4=n/4+1 by omega, show (n+2)%4=0 by omega]; simp [initial,pow_succ]; omega)
    | (rw [show (n+2)/4=n/4+1 by omega, show (n+2)%4=1 by omega]; simp [initial,pow_succ]; omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem base (n : ℕ) (h : n < 4) : Extremal n (value n) := by
  have upper : ∀ j ∈ range 4, ∀ S ∈ (range (2^j)).powerset, Free j S → S.card ≤ value j := by decide
  refine ⟨fun S hs hf => upper n (mem_range.mpr h) S (mem_powerset.mpr hs) hf,?_⟩
  interval_cases n
  · exact ⟨{0},by decide,by decide,by decide⟩
  · exact ⟨{0},by decide,by decide,by decide⟩
  · exact ⟨{0,2},by decide,by decide,by decide⟩
  · exact ⟨{0,2,5},by decide,by decide,by decide⟩

theorem exact_value (n : ℕ) : Extremal n (value n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 4
    · exact base n small
    obtain ⟨t,rfl⟩ : ∃ t, n=t+4 := ⟨n-4,by omega⟩
    have low := ih t (by omega)
    have two := ih (t+2) (by omega)
    rw [period]
    refine ⟨fun S hs hf => (upper_step two low hs hf).trans (max_le (interlace t) le_rfl),?_⟩
    obtain ⟨A,ha,free,size⟩ := low.attained
    exact ⟨lift A,lift_range ha,lift_free free,by rw [lift_card,size]⟩

end Green65DyadicIndependence
