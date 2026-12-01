import Green33PrimeSparseRepairBound
import Green33StrictReduction

/-! A sparse-hole criterion for Green's explicitly prime-restricted question. -/

open Finset Filter Real
open scoped Pointwise Topology

namespace Green33PrimeRepair

/-- Ordinary two-bases along a prescribed set of moduli. -/
def ordinaryOn (P : ℕ+ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ q : ℕ+ in atTop, P q ∧ ∃ A : Finset (ZMod q),
    A + A = univ ∧ |(A.card : ℝ) / √q - √2| < ε

/-- Require two different summands along the same set of moduli. -/
def strictOn (P : ℕ+ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ q : ℕ+ in atTop, P q ∧ ∃ A : Finset (ZMod q),
    Green33StrictReduction.StrictCover A ∧ |(A.card : ℝ) / √q - √2| < ε

/-- Only an upper size budget is imposed. Ordinary holes are counted before any repairs. -/
def sparseOn (P : ℕ+ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ q : ℕ+ in atTop, P q ∧ ∃ A : Finset (ZMod q),
    (A.card : ℝ) / √q ≤ √2 + δ ∧ weight q * (holes A).card / √q ≤ δ

theorem strict_ordinary {P : ℕ+ → Prop} (h : strictOn P) : ordinaryOn P := by
  intro ε hε
  apply (h ε hε).mono
  rintro q ⟨hp, A, hA, hk⟩
  refine ⟨hp, A, eq_univ_of_forall (fun x => ?_), hk⟩
  obtain ⟨a, ha, b, hb, _, hs⟩ := hA x
  exact mem_add.mpr ⟨a, ha, b, hb, hs⟩

theorem ordinary_sparse {P : ℕ+ → Prop} (h : ordinaryOn P) : sparseOn P := by
  intro δ hδ
  apply (h δ hδ).mono
  rintro q ⟨hp, A, hA, hk⟩
  refine ⟨hp, A, by linarith [(abs_lt.mp hk).2], ?_⟩
  simpa [holes, hA] using hδ.le

theorem sparse_strict (h : IntegerBound) {P : ℕ+ → Prop} (hP : sparseOn P) :
    strictOn P := by
  obtain ⟨K, hK, hrepair⟩ := repair_bound h
  intro ε hε
  let δ := min 1 (ε / (2 * (1 + 5 * K)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left ..
  have hδK : δ * (1 + 5 * K) ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (1 + 5 * K)) := min_le_right ..
    have hh := (le_div_iff₀ (show 0 < 2 * (1 + 5 * K) by positivity)).mp hle
    linarith
  have hsmall : ∀ᶠ q : ℕ in atTop, weight q < δ :=
    (tendsto_order.mp weight_tends).2 δ hδ
  have hpos : ∀ᶠ q : ℕ in atTop, 0 ≤ weight q := by
    filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
      with q hq
    exact div_nonneg (log_nonneg hq) (zero_le_one.trans hq)
  have hev := tendsto_PNat_val_atTop_atTop.eventually (hrepair.and (hsmall.and hpos))
  apply ((hP δ hδ).and_eventually hev).mono
  rintro q ⟨⟨hp, A, hk, hh⟩, hr, hw, hwp⟩
  obtain ⟨S, _, hS, hcard⟩ := hr inferInstance A
  have hs : 0 < √(q : ℝ) := sqrt_pos.mpr (by exact_mod_cast q.2)
  have hg := Green33StrictReduction.strict_size_gap (A := S) hS
  have hlo : √2 ≤ (S.card : ℝ) / √q := (le_div_iff₀ hs).mpr (by linarith)
  have hk' : (A.card : ℝ) / √q ≤ 3 := by
    have h2 : √(2 : ℝ) ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  have hweighted : weight q * (1 + (A.card : ℝ) / √q) ≤ 4 * δ := by
    calc weight q * (1 + (A.card : ℝ) / √q) ≤ weight q * 4 :=
            mul_le_mul_of_nonneg_left (by linarith) hwp
         _ ≤ 4 * δ := by linarith
  have hnorm : (S.card : ℝ) / √q ≤ A.card / √q + K *
      (weight q * (1 + A.card / √q) + weight q * (holes A).card / √q) := by
    calc (S.card : ℝ) / √q ≤
            (A.card + K * weight q * (√q + (holes A).card + A.card)) / √q :=
              div_le_div_of_nonneg_right hcard hs.le
         _ = _ := by field_simp; ring
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hweighted hh) hK.le
  refine ⟨hp, S, hS, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [hnorm, hk, hsum, hδK, hε]

theorem ordinary_iff_sparse (h : IntegerBound) (P : ℕ+ → Prop) :
    ordinaryOn P ↔ sparseOn P := ⟨ordinary_sparse, fun hP => strict_ordinary (sparse_strict h hP)⟩

theorem strict_iff_sparse (h : IntegerBound) (P : ℕ+ → Prop) :
    strictOn P ↔ sparseOn P := ⟨fun hP => ordinary_sparse (strict_ordinary hP), sparse_strict h⟩

end Green33PrimeRepair

#print axioms Green33PrimeRepair.ordinary_iff_sparse
#print axioms Green33PrimeRepair.strict_iff_sparse
