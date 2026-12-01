import Mathlib

/-! A finite prefix certificate bounding the number of occupied sites in a binary sequence. -/

namespace Green7SeedExcursions

/-- The history stores the occupied positions since the last reset, most recent first. -/
def available (seed : ℕ → Bool) (n : ℕ) (seen : List ℕ) : Bool :=
  (seen.filter (fun x ↦ seed (n-x))).length ≤ 1

/-- Check every initial excursion of positive excess. Zero excess permits a restart. -/
def check (seed : ℕ → Bool) (cost weight bound : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, n, debt, seen =>
      (debt ≤ bound) &&
      (debt ≤ cost || check seed cost weight bound fuel (n+1) (debt-cost) seen) &&
      (!available seed n seen || debt+weight ≤ cost ||
        check seed cost weight bound fuel (n+1) (debt+weight-cost) (n::seen))

/-- Individual occupied sites have at most one occupied predecessor at a seed distance.
The offset permits applying the same certificate to every sufficiently late interval. -/
def Legal (seed : ℕ → Bool) (word : ℕ → Bool) : Prop :=
  ∀ n, word n = true → ∀ a b, a < n → b < n → word a = true → word b = true →
    seed (n-a) = true → seed (n-b) = true → a=b

theorem filter_length_le_one {p : ℕ → Bool} {xs : List ℕ} (hn : xs.Nodup)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a=b) :
    (xs.filter p).length ≤ 1 := by
  generalize he : xs.filter p = ys
  cases ys with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hne : a ≠ b := by
        have hd := hn.filter p
        rw [he,List.nodup_cons] at hd
        exact fun eq ↦ hd.1 (by simp [eq])
      have get {k : ℕ} (hk : k ∈ a::b::rest) : k ∈ xs ∧ p k = true :=
        List.mem_filter.mp (he ▸ hk)
      have ha := get (k:=a) (by simp)
      have hb := get (k:=b) (by simp)
      exact (hne (h a ha.1 b hb.1 ha.2 hb.2)).elim

theorem available_of_legal {seed word : ℕ → Bool} (hw : Legal seed word)
    {n : ℕ} {seen : List ℕ} (hs : seen.Nodup) (hprev : ∀ a ∈ seen, a<n ∧ word a=true)
    (ht : word n = true) : available seed n seen = true := by
  apply decide_eq_true
  apply filter_length_le_one hs
  intro a ha b hb sa sb
  exact hw n ht a b (hprev a ha).1 (hprev b hb).1 (hprev a ha).2 (hprev b hb).2 sa sb

end Green7SeedExcursions
