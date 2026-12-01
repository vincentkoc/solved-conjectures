import Green9AveragePermutationOverlap
import Green9RareSymbolCover

/-! # Transferring the four-letter density Hales–Jewett theorem to permutation overlap -/

open Filter Combinatorics Green9FourTermProgressions Green9FourSymbolPopulations
open Green9OrbitIncidences Green9RareSymbolCover Green9AveragePermutationOverlap
open scoped Topology Classical

namespace Green9DensityTransfer

def FourLetterDensity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ B : Finset (Fin d → Fin 4),
    ε * (4:ℝ)^d ≤ B.card → ∃ L : Line (Fin 4) (Fin d), ∀ j, L j ∈ B

theorem line_max_small (h : FourLetterDensity) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ d : ℕ in atTop, (lineFreeMax d : ℝ) ≤ ε * 4^d := by
  classical
  filter_upwards [h ε he] with d hd
  let T := Finset.univ.powerset.filter (fun B : Finset (Fin d → Fin 4) ↦
    ∀ L : Line (Fin 4) (Fin d), ¬∀ j, L j ∈ B)
  have ht : (∅ : Finset (Fin d → Fin 4)) ∈ T := by simp [T]
  obtain ⟨B, hB, heq⟩ := Finset.exists_mem_eq_sup T ⟨_, ht⟩ Finset.card
  change ((T.sup Finset.card : ℕ) : ℝ) ≤ _
  rw [heq]
  by_contra! hb
  obtain ⟨L, hl⟩ := hd B hb.le
  exact (Finset.mem_filter.mp hB).2 L hl

theorem rare_small (d : ℕ) {r ε : ℝ} (hr : 3<r) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ((Finset.univ.filter (fun x : Word (Fin n) ↦ ¬rich d x)).card : ℝ)
 ≤ ε * r^n := by
  let k := 2 * d
  have hr0 : 0<r := by linarith
  have hq : ‖(3:ℝ)/r‖<1 := by rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one hr0]; exact hr
  have ht := (summable_pow_mul_geometric_of_norm_lt_one k hq).tendsto_atTop_zero
  have hz : Tendsto (fun n : ℕ ↦ (10 * (5:ℝ)^k) * ((n:ℝ)^k * (3/r)^n)) atTop (𝓝 0) := by
    simpa using (ht.const_mul (10 * (5:ℝ)^k))
  filter_upwards [hz.eventually_lt_const he, eventually_ge_atTop k] with n hn hkn
  have ha := rare_bound (d := d) (n := n) hkn
  have hb := Nat.choose_le_pow n k
  have hc : (3:ℝ)^(n-k) ≤ 3^n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)
  have hh : (10 * (5:ℝ)^k) * ((n:ℝ)^k * 3^n) ≤ ε * r^n := by
    replace hn := hn.le
    rw [div_pow] at hn
    calc
      _ = ((10 * (5:ℝ)^k) * ((n:ℝ)^k * (3^n/r^n))) * r^n := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  calc
    _ ≤ (10:ℝ) * n.choose k * (5^k * 3^(n-k)) := by exact_mod_cast ha
    _ ≤ (10:ℝ) * (n:ℝ)^k * (5^k * 3^n) := by
      gcongr
      exact_mod_cast hb
    _ ≤ ε * r^n := by convert hh using 1; ring

theorem asymmetry (h : FourLetterDensity) {r ε : ℝ} (hr : 3<r) (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word (Fin n)), (A : Set (Word (Fin n))).IsAPOfLengthFree 4 →
      r^n ≤ A.card → ∃ g : Equiv.Perm (Fin n), (overlap A g : ℝ) ≤ ε * A.card := by
  obtain ⟨d, hd⟩ := (line_max_small h (half_pos he)).exists
  filter_upwards [rare_small d hr (half_pos he)] with n hn
  intro A hA hsize
  obtain ⟨g, hg⟩ := finite_overlap A hA d
  have ht : (A.filter (fun x ↦ ¬rich d x)).card ≤
      (Finset.univ.filter (fun x : Word (Fin n) ↦ ¬rich d x)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have ht' : ((A.filter (fun x ↦ ¬rich d x)).card : ℝ) ≤ (ε/2) * A.card :=
    (by exact_mod_cast ht : _ ≤ _).trans (hn.trans (mul_le_mul_of_nonneg_left hsize (half_pos he).le))
  have hg' : (4:ℝ)^d * overlap A g ≤ (lineFreeMax d : ℝ) * A.card +
      (4:ℝ)^d * (A.filter (fun x ↦ ¬rich d x)).card := by exact_mod_cast hg
  refine ⟨g, (le_of_mul_le_mul_left (a := (4:ℝ)^d) ?_ (by positivity))⟩
  calc
    _ ≤ _ := hg'
    _ ≤ (ε/2 * 4^d) * A.card + (4:ℝ)^d * ((ε/2) * A.card) :=
      add_le_add (mul_le_mul_of_nonneg_right hd (by positivity))
        (mul_le_mul_of_nonneg_left ht' (by positivity))
    _ = _ := by ring

end Green9DensityTransfer
