import Mathlib

/-! Sharp finite upper bounds for a path with a prescribed sequence of triangular digit constraints. -/

open Finset

namespace Green95CarryPathBudgets

def reflect (g : ℕ) (b : Bool) (i : ℕ) : ℕ := if b then g - 1 - i else i

theorem reflect_lt {g i : ℕ} (hi : i < g) (b : Bool) : reflect g b i < g := by
  cases b <;> simp [reflect] <;> omega

def lowStep (g : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range (g-i), f j

def envelope (g : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n+1 => lowStep g (envelope g n)

def ways (g : ℕ) : List Bool → ℕ → ℕ
  | [] => fun _ => 1
  | b :: bs => fun i => ∑ j ∈ range (g - reflect g b i), ways g bs (reflect g b j)

theorem envelope_antitone (g n : ℕ) : Antitone (envelope g n) := by
  cases n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n =>
    intro i j hij
    change (∑ x ∈ range (g-j), envelope g n x) ≤ ∑ x ∈ range (g-i), envelope g n x
    exact sum_le_sum_of_subset (range_mono (by omega : g-j ≤ g-i))

theorem reflected_sum_le {g t : ℕ} (ht : t ≤ g) {f : ℕ → ℕ} (hf : Antitone f) :
    ∑ j ∈ range t, f (g-1-j) ≤ ∑ j ∈ range t, f j := by
  calc
    _ = ∑ j ∈ range t, (fun j => f (g-t+j)) (t-1-j) := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      congr 1
      omega
    _ = ∑ j ∈ range t, f (g-t+j) := sum_range_reflect (fun j => f (g-t+j)) t
    _ ≤ _ := sum_le_sum (fun j _ => hf (by omega))

theorem two_reflections_le {g t : ℕ} (ht : t ≤ g) {f : ℕ → ℕ} (hf : Antitone f)
    (a b : Bool) :
    ∑ j ∈ range t, f (reflect g a (reflect g b j)) ≤ ∑ j ∈ range t, f j := by
  cases a <;> cases b <;> simp only [reflect, Bool.false_eq_true, if_false, if_true]
  · exact le_rfl
  · exact reflected_sum_le ht hf
  · exact reflected_sum_le ht hf
  · apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    have he : g-1-(g-1-j) = j := by omega
    rw [he]

theorem majorization (g : ℕ) (bs : List Bool) :
    ∃ b, ∀ i < g, ways g bs i ≤ envelope g bs.length (reflect g b i) := by
  induction bs with
  | nil => exact ⟨false, fun _ _ => le_rfl⟩
  | cons b bs ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨b, fun i _ => ?_⟩
    change (∑ j ∈ range (g - reflect g b i), ways g bs (reflect g b j)) ≤
      ∑ j ∈ range (g - reflect g b i), envelope g bs.length j
    refine le_trans (sum_le_sum (fun j hj => ha (reflect g b j) (reflect_lt ?_ b))) ?_
    · exact lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le ..)
    · exact two_reflections_le (Nat.sub_le ..) (envelope_antitone g bs.length) a b

theorem total_le (g : ℕ) (bs : List Bool) :
    ∑ i ∈ range g, ways g bs i ≤ ∑ i ∈ range g, envelope g bs.length i := by
  obtain ⟨b, hb⟩ := majorization g bs
  refine le_trans (sum_le_sum (fun i hi => hb i (mem_range.mp hi))) ?_
  cases b
  · exact le_rfl
  · exact reflected_sum_le le_rfl (envelope_antitone g bs.length)

theorem all_low (g n i : ℕ) :
    ways g (List.replicate n false) i = envelope g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ways, envelope, lowStep, reflect, ih]

end Green95CarryPathBudgets
