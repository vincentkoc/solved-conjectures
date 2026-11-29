import Green53UniformSliceCounts
import Green53VanishingRowLoss

/-! # Square-root windows after deleting a vanishing proportion of input columns -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings Green53HeavyBasisWindows
open scoped Classical
variable {I:Type*} [Fintype I]

theorem full_card {n:ℕ} (np:0<n) (b:I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:I → V (Fin n)) (S:I → Finset (Fin n)) (a:ℝ) :
    (retained_region b c S (a/2)).card ≤ (univ.filter (fun x:V (Fin n) => ∀ i,
      ((n:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/Real.sqrt n<a)).card+
      (dropped b c S (a/2*Real.sqrt n)).card := by
  classical
  let G := univ.filter (fun x:V (Fin n) => ∀ i,((n:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/Real.sqrt n<a)
  let B := dropped b c S (a/2*Real.sqrt n)
  have h : retained_region b c S (a/2) ⊆ G∪B := by
    intro x hx
    by_cases bad:x∈B
    · exact mem_union_right _ bad
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i => ?_⟩
    have sp := Real.sqrt_pos.mpr (show 0<(n:ℝ) by exact_mod_cast np)
    have small := (div_lt_iff₀ sp).mp ((mem_filter.mp hx).2 i)
    have rest : partialSum ((S i)ᶜ : Finset (Fin n)) (c i) (b i x) < a/2*Real.sqrt n := by
      apply lt_of_le_of_lt (le_abs_self _)
      apply lt_of_not_ge
      intro opp
      apply bad
      apply (mem_dropped _ _ _ _ _).mpr
      exact ⟨i,by convert opp using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _⟩
    apply (div_lt_iff₀ sp).mpr
    have eq := full_reading (b i) (c i) x (S i)
    rw [Fintype.card_fin] at eq
    have same : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
    rw [same] at eq
    have tail : partialSum ((S i)ᶜ : Finset (Fin n)) (c i) (b i x) =
      ((n:ℝ)-2*(hammingDist (b i x) (c i):ℝ))-partialSum (S i) (c i) (b i x) := by
      linarith only [eq]
    linarith
  exact (card_le_card h).trans (card_union_le G B)

theorem exceptional_windows (b:(n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:(n:ℕ) → I → V (Fin n)) (L:(n:ℕ) → Finset (Fin n)) (D:ℕ → ℕ)
    (little:Tendsto (fun n:ℕ => (((L n)ᶜ : Finset (Fin n)).card:ℝ)/n) atTop (𝓝 0))
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop,∀ j∈L n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (a:ℝ) (ap:0<a) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop,η≤((univ.filter (fun x:V (Fin n) => ∀ i,
      ((n:ℝ)-2*(hammingDist (b n i x) (c n i):ℝ))/Real.sqrt n<a)).card:ℝ)/(2:ℝ)^n := by
  classical
  have pick := fun n i => basis_representatives (b n i) (L n)
  choose S nz inj loss using pick
  obtain ⟨η,ep,good⟩ := retained_frequency b c L S D nz inj sparse incidence (a/2) (half_pos ap)
  let H := fun n => ((L n)ᶜ : Finset (Fin n)).card
  have bound (n:ℕ) (i:I) : ((S n i)ᶜ : Finset (Fin n)).card≤H n := by
    convert loss n i using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  have thin := vanishing_tail b c S H (a/2) (half_pos ap) bound little
  have negligible := thin.eventually_lt_const (half_pos ep)
  refine ⟨η/2,half_pos ep,?_⟩
  filter_upwards [good,negligible,eventually_gt_atTop (0:ℕ)] with n gn hn np
  have counts := full_card np (b n) (c n) (S n) a
  have realcounts := (show ((retained_region (b n) (c n) (S n) (a/2)).card:ℝ) ≤
    ((univ.filter (fun x:V (Fin n) => ∀ i,((n:ℝ)-2*(hammingDist (b n i x) (c n i):ℝ))/Real.sqrt n<a)).card:ℝ)+
    ((dropped (b n) (c n) (S n) (a/2*Real.sqrt n)).card:ℝ) by exact_mod_cast counts)
  have scaled := div_le_div_of_nonneg_right realcounts (by positivity : 0≤(2:ℝ)^n)
  rw [add_div] at scaled
  linarith
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.full_card
#print axioms Green53ExceptionalColumns.exceptional_windows
