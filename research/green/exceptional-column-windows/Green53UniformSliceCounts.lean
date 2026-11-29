import Green53LowIncidenceSlices
import Green53TranslatedSubcubeAverages

/-! # A uniform retained-coordinate count in the whole cube -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings Green53HeavyBasisWindows
open scoped Classical
variable {I:Type*} [Fintype I]

noncomputable def retained_region {n:ℕ} (b:I → V (Fin n) ≃ₗ[F] V (Fin n)) (c:I → V (Fin n))
    (S:I → Finset (Fin n)) (a:ℝ) :=
  univ.filter (fun x:V (Fin n) => ∀ i,partialSum (S i) (c i) (b i x)/Real.sqrt n<a)

theorem retained_frequency (b:(n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:(n:ℕ) → I → V (Fin n)) (L:(n:ℕ) → Finset (Fin n)) (S:(n:ℕ) → I → Finset (Fin n))
    (D:ℕ → ℕ)
    (nz:∀ n i,∀ j∈S n i, mask (L n) (row (b n i) j)≠0)
    (inj:∀ n i, Set.InjOn (fun j => mask (L n) (row (b n i) j)) (S n i))
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop,∀ j∈L n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (a:ℝ) (ap:0<a) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop,η≤((retained_region (b n) (c n) (S n) a).card:ℝ)/(2:ℝ)^n := by
  classical
  let P (n:ℕ) (x:V (Fin n)) := ∀ i,partialSum (S n i) (c n i) (b n i x)/Real.sqrt n<a
  let count (n:ℕ) (x:V (Fin n)) := (univ.filter (fun y => P n (x+mask (L n) y))).card
  have minimum (n:ℕ) : ∃ x,∀ y,count n x≤count n y := by
    obtain ⟨x,_,hx⟩ := exists_min_image univ (count n) univ_nonempty
    exact ⟨x,fun y => hx y (mem_univ _)⟩
  choose z hz using minimum
  obtain ⟨η,ep,hit⟩ := slice_frequency b c z L S D nz inj sparse incidence a ap
  refine ⟨η,ep,?_⟩
  filter_upwards [hit] with n hn
  have lower : count n (z n) ≤ (univ.filter (P n)).card := min_slice_le_global (mask (L n)) (P n) _ (hz n)
  have low : η≤(count n (z n):ℝ)/(2:ℝ)^n := by
    convert hn using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  apply low.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have eq : retained_region (b n) (c n) (S n) a = univ.filter (P n) := by ext x; simp [retained_region,P]
  rw [eq]
  exact_mod_cast lower
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.retained_region
#print axioms Green53ExceptionalColumns.retained_frequency
