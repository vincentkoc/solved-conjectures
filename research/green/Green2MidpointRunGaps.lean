import Mathlib

/-! A run starts at a point whose predecessor at distance `h` is absent. -/

namespace Green2MidpointRunGaps

def starts (B : Finset ℤ) (h : ℤ) : Finset ℤ :=
  B.filter fun b => b - h ∉ B

def cut (B : Finset ℤ) (h x : ℤ) : Finset ℤ :=
  (starts B h).filter fun b => b ≤ 2 * x

theorem cut_lt_of_sum_mem {B : Finset ℤ} {h x y : ℤ} (hh : 0 < h) (hxy : x < y)
    (hx : 2 * x ∉ B) (hmem : x + y ∈ B)
    (aligned : ∀ b ∈ B, h ∣ b - 2 * x) :
    (cut B h x).card < (cut B h y).card := by
  let U := B.filter fun b => 2 * x < b
  have hu : x + y ∈ U := Finset.mem_filter.mpr ⟨hmem, by omega⟩
  let b := U.min' ⟨_, hu⟩
  have hb := Finset.mem_filter.mp (show b ∈ U from U.min'_mem _)
  have hle : b ≤ x + y := U.min'_le _ hu
  have hstep := Int.le_of_dvd (show 0 < b - 2 * x by omega) (aligned b hb.1)
  have hstart : b ∈ starts B h := by
    refine Finset.mem_filter.mpr ⟨hb.1, ?_⟩
    intro hp
    by_cases he : b - h = 2 * x
    · exact hx (he ▸ hp)
    · have hm : b - h ∈ U := Finset.mem_filter.mpr ⟨hp, by omega⟩
      have := U.min'_le _ hm
      change b ≤ b - h at this
      omega
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨b, Finset.mem_filter.mpr ⟨hstart, by omega⟩,
      fun ha => (by have := (Finset.mem_filter.mp ha).2; omega)⟩
  · intro c hc
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩

theorem unblocked_card {U B : Finset ℤ} {h : ℤ} {M : ℕ} (hh : 0 < h)
    (aligned : ∀ x ∈ U, ∀ b ∈ B, h ∣ b - 2 * x)
    (bound : ∀ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, x < y → x + y ∉ B) → S.card ≤ M) :
    (U.filter fun x => 2 * x ∉ B).card ≤ M * ((starts B h).card + 1) := by
  let V := U.filter fun x => 2 * x ∉ B
  let f := fun x => (cut B h x).card
  have hf : ∀ x ∈ V, f x ∈ Finset.range ((starts B h).card + 1) := by
    intro x _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..))
  simpa using Finset.card_le_mul_card_image_of_maps_to hf M (fun b _ => by
    apply bound
    · intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    · intro x hx y hy hxy hsum
      obtain ⟨hxv, hfx⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hfy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hxu, hxb⟩ := Finset.mem_filter.mp hxv
      have hc : f x < f y := cut_lt_of_sum_mem hh hxy hxb hsum (aligned x hxu)
      omega)

theorem blocked_card {U B : Finset ℤ} {h : ℤ} (hh : 0 < h)
    (aligned : ∀ x ∈ U, ∀ y ∈ U, h ∣ x - y) :
    2 * (U.filter fun x => 2 * x ∈ B).card ≤ B.card + (starts B h).card := by
  let T := U.filter fun x => 2 * x ∈ B
  let V := T.filter fun x => 2 * x - h ∈ B
  let W := T.filter fun x => 2 * x - h ∉ B
  let f := fun x : ℤ => 2 * x
  let g := fun x : ℤ => 2 * x - h
  have hf : Function.Injective f := by intro x y he; dsimp [f] at he; omega
  have hg : Function.Injective g := by intro x y he; dsimp [g] at he; omega
  have hdis : Disjoint (T.image f) (V.image g) := by
    apply Finset.disjoint_left.mpr
    intro _ hx hy
    obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
    dsimp [g, f] at he
    obtain ⟨a, ha⟩ := aligned y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      x (Finset.mem_filter.mp hxt).1
    have hz : h * (2*a - 1) = 0 := by linear_combination 2 * (-(ha)) + he
    rcases mul_eq_zero.mp hz with hzero | hzero <;> omega
  have hb : T.card + V.card ≤ B.card := by
    rw [← Finset.card_image_of_injective T hf, ← Finset.card_image_of_injective V hg,
      ← Finset.card_union_of_disjoint hdis]
    apply Finset.card_le_card
    intro b hb
    rcases Finset.mem_union.mp hb with ht | hv
    · obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hx).2
    · obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hx).2
  have hw : W.card ≤ (starts B h).card := by
    rw [← Finset.card_image_of_injective W hf]
    apply Finset.card_le_card
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, hp⟩
  have ht : V.card + W.card = T.card := T.card_filter_add_card_filter_not _
  change 2 * T.card ≤ _
  omega

theorem fibre_budget {U B : Finset ℤ} {h : ℤ} {M : ℕ} (hh : 0 < h)
    (ha : ∀ x ∈ U, ∀ y ∈ U, h ∣ x - y)
    (hb : ∀ x ∈ U, ∀ b ∈ B, h ∣ b - 2 * x)
    (hm : ∀ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, x < y → x + y ∉ B) → S.card ≤ M) :
    2 * U.card ≤ B.card + (starts B h).card + 2 * (M * ((starts B h).card + 1)) := by
  have hpos := blocked_card (B := B) hh ha
  have hneg := unblocked_card hh hb hm
  have := U.card_filter_add_card_filter_not (fun x => 2 * x ∈ B)
  omega

end Green2MidpointRunGaps
