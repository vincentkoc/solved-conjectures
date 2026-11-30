import Green51HypergeometricAtomLaw
import Green51IncidenceHistogramExchanges

/-! # The expected histogram for a row-regular incidence system -/

open scoped Pointwise

open Finset Green51BalancedOmissions
namespace Green51CrossSumProfiles
open scoped Classical
variable {V W : Type*} [DecidableEq V]

theorem row_sum (Y : Finset W) (H : W→Finset V) (B : Finset V) (j : ℕ) :
    statistic Y H B j=∑ y∈Y,if (B∩H y).card=j then (1:ℝ) else 0 := by
  classical
  unfold statistic rows
  rw [←sum_filter];simp

theorem expected_count (E : Finset V) (Y : Finset W) (H : W→Finset V) {a b j : ℕ}
    (regular : ∀ y∈Y,H y⊆E ∧ (H y).card=a) (small : j≤b) :
    (∑ B∈E.powersetCard b,statistic Y H B j)/(E.powersetCard b).card=
      Y.card*atom E.card a b j := by
  classical
  let S := E.powersetCard b
  have each (y : W) (hy : y∈Y) :
      (∑ B∈S,if (B∩H y).card=j then (1:ℝ) else 0)/S.card=atom E.card a b j := by
    obtain ⟨inside,size⟩ := regular y hy
    have h := marginal_exact (E:=E) (X:=H y) inside (b:=b) (j:=j) small
    rw [slice_event E b (fun B => (B∩H y).card=j),size] at h
    simpa [S,←sum_filter] using h
  simp_rw [row_sum]
  rw [sum_comm,sum_div]
  rw [sum_congr rfl each];simp

noncomputable def fraction (Y : Finset W) (H : W→Finset V) (B : Finset V) (j : ℕ) : ℝ :=
  statistic Y H B j/Y.card

theorem histogram_mean (E : Finset V) (Y : Finset W) (H : W→Finset V) {a b j : ℕ}
    (pos : Y.Nonempty) (regular : ∀ y∈Y,H y⊆E ∧ (H y).card=a) (small : j≤b) :
    (∑ B∈E.powersetCard b,fraction Y H B j)/(E.powersetCard b).card=atom E.card a b j := by
  have hp : (0:ℝ)<Y.card := by exact_mod_cast pos.card_pos
  unfold fraction
  rw [←sum_div,div_right_comm,expected_count E Y H regular small,mul_div_cancel_left₀ _ (ne_of_gt hp)]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.row_sum
#print axioms Green51CrossSumProfiles.expected_count
#print axioms Green51CrossSumProfiles.fraction
#print axioms Green51CrossSumProfiles.histogram_mean
