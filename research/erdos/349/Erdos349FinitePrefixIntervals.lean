import Mathlib

/-! Finite intervals in subset sums of distinct labels with nonnegative integer weights. -/

open Finset Filter

namespace Erdos349Prefix

variable {ι : Type*} [DecidableEq ι]

/-- Labels visible before the given cutoff. -/
def labels (f : ℕ → ι) (n : ℕ) : Finset ι := (range n).image f

/-- Integer sums obtained from subsets of the prefix labels. -/
def sums (f : ℕ → ι) (w : ι → ℤ) (n : ℕ) : Finset ℤ :=
  (labels f n).powerset.image fun B => ∑ b ∈ B, w b

/-- A full representation still uses a finite set of distinct labels. -/
def represented (f : ℕ → ι) (w : ι → ℤ) (m : ℤ) : Prop :=
  ∃ B : Finset ι, (B : Set ι) ⊆ Set.range f ∧ ∑ b ∈ B, w b = m

/-- All sufficiently large integers have a representation. -/
def complete (f : ℕ → ι) (w : ι → ℤ) : Prop := ∀ᶠ m : ℤ in atTop, represented f w m

/-- The prefix attains a consecutive interval of the given length. -/
def window (f : ℕ → ι) (w : ι → ℤ) (n : ℕ) (T L : ℤ) : Prop :=
  Ico T (T + L) ⊆ sums f w n

theorem labels_mono (f : ℕ → ι) {i j : ℕ} (h : i ≤ j) : labels f i ⊆ labels f j :=
  image_subset_image (range_mono h)

theorem sums_mono (f : ℕ → ι) (w : ι → ℤ) {i j : ℕ} (h : i ≤ j) : sums f w i ⊆ sums f w j :=
  image_subset_image (powerset_mono.mpr (labels_mono f h))

theorem attained {f : ℕ → ι} {w : ι → ℤ} {n : ℕ} {m : ℤ} (h : m ∈ sums f w n) :
    represented f w m := by
  obtain ⟨B, hB, hs⟩ := mem_image.mp h
  refine ⟨B, fun b hb => ?_, hs⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp (mem_powerset.mp hB hb)
  exact ⟨i, hi⟩

theorem localize {f : ℕ → ι} {w : ι → ℤ} (hmono : Monotone (w ∘ f))
    (hpos : ∀ i, 0 ≤ w (f i)) {j : ℕ} {m : ℤ} (hm : m < w (f j))
    (h : represented f w m) : m ∈ sums f w j := by
  obtain ⟨B, hB, rfl⟩ := h
  refine mem_image.mpr ⟨B, mem_powerset.mpr (fun b hb => ?_), rfl⟩
  obtain ⟨i, rfl⟩ := hB hb
  have hle : w (f i) ≤ ∑ b ∈ B, w b := by
    apply single_le_sum _ hb
    intro v hv
    obtain ⟨l, rfl⟩ := hB hv
    exact hpos l
  have hi : i < j := by
    by_contra! too
    exact (not_lt_of_ge (hmono too)) (hle.trans_lt hm)
  exact mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩

theorem append {f : ℕ → ι} {w : ι → ℤ} {n : ℕ} {m : ℤ}
    (fresh : f n ∉ labels f n) (hm : m ∈ sums f w n) : m + w (f n) ∈ sums f w (n + 1) := by
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hm
  have sub := mem_powerset.mp hb
  have outside : f n ∉ B := fun h => fresh (sub h)
  refine mem_image.mpr ⟨insert (f n) B, mem_powerset.mpr ?_, by simp [outside, add_comm]⟩
  exact insert_subset (mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩)
    (sub.trans (labels_mono f (by omega)))

theorem fresh_of_gap {f : ℕ → ι} {w : ι → ℤ} (hmono : Monotone (w ∘ f))
    {n : ℕ} (gap : w (f n) < w (f (n + 1))) : f (n + 1) ∉ labels f (n + 1) := by
  rintro h
  obtain ⟨i, hi, he⟩ := mem_image.mp h
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hle : w (f i) ≤ w (f n) := hmono hin
  rw [he] at hle
  exact gap.not_ge hle

/-- Completeness itself forces a window in the prefix, even with repeated early labels. -/
theorem forced_window {f : ℕ → ι} {w : ι → ℤ} (hmono : Monotone (w ∘ f))
    (hpos : ∀ i, 0 ≤ w (f i)) {T : ℤ} (hT : ∀ m ≥ T, represented f w m)
    {j : ℕ} (fresh : f j ∉ labels f j) (gap : T + w (f j) ≤ w (f (j + 1)))
    (slack : T + w (f (j + 1)) ≤ 2 * w (f j)) :
    window f w (j + 1) T (w (f (j + 1))) := by
  intro m hm
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hm
  by_cases h : m < w (f (j + 1))
  · exact localize hmono hpos h (hT _ hlo)
  · have hsmall : m - w (f j) < w (f j) := by omega
    have hu := localize hmono hpos hsmall (hT _ (by omega))
    simpa using append fresh hu

/-- A single finite prefix window propagates when successive fresh weights at most double. -/
theorem bootstrap {f : ℕ → ι} {w : ι → ℤ} {j : ℕ} {T : ℤ}
    (hwin : window f w j T (w (f j))) (fresh : ∀ n ≥ j, f n ∉ labels f n)
    (double : ∀ n ≥ j, w (f (n + 1)) ≤ 2 * w (f n))
    (hlim : Tendsto (w ∘ f) atTop atTop) : complete f w := by
  have all (n : ℕ) (hn : j ≤ n) : window f w n T (w (f n)) := by
    induction n, hn using Nat.le_induction with
    | base => exact hwin
    | succ n hn ih =>
      intro m hm
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hm
      by_cases h : m < T + w (f n)
      · exact sums_mono f w (by omega) (ih (mem_Ico.mpr ⟨hlo, h⟩))
      · have hupper := double n hn
        have hu : m - w (f n) ∈ Ico T (T + w (f n)) := mem_Ico.mpr ⟨by omega, by omega⟩
        simpa using append (fresh n hn) (ih hu)
  apply eventually_atTop.mpr
  refine ⟨T, fun m hm => ?_⟩
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop j).and
    (hlim.eventually_ge_atTop (m - T + 1))).exists
  change m - T + 1 ≤ w (f n) at hlarge
  exact attained (all n hn (mem_Ico.mpr ⟨hm, by omega⟩))

end Erdos349Prefix

#print axioms Erdos349Prefix.forced_window
#print axioms Erdos349Prefix.bootstrap
