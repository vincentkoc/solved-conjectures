import Green51UniformSubsetVariance

/-! # Sensitivity of a representation histogram to exchanging one sampled label -/

open scoped Pointwise

open Finset Green51UniformSliceConcentration
namespace Green51CrossSumProfiles
open scoped Classical
variable {V W : Type*} [DecidableEq V]

noncomputable def column (Y : Finset W) (H : W→Finset V) (x : V) := Y.filter fun y => x∈H y

noncomputable def rows (Y : Finset W) (H : W→Finset V) (B : Finset V) (j : ℕ) :=
  Y.filter fun y => (B∩H y).card=j

noncomputable def statistic (Y : Finset W) (H : W→Finset V) (B : Finset V) (j : ℕ) : ℝ :=
  (rows Y H B j).card

theorem row_unchanged (B X : Finset V) {x : V} (out : x∉X) : insert x B∩X=B∩X := by
  ext z
  by_cases h : z=x
  · subst z;simp [out]
  · simp [h]

theorem insert_loss (Y : Finset W) (H : W→Finset V) (B : Finset V) (x : V) (j : ℕ) :
    |statistic Y H (insert x B) j-statistic Y H B j|≤(column Y H x).card := by
  classical
  let U := rows Y H (insert x B) j
  let T := rows Y H B j
  let K := column Y H x
  have left : U⊆T∪K := by
    intro y hy
    obtain ⟨inY,eq⟩ := mem_filter.mp hy
    by_cases h : x∈H y
    · exact mem_union_right _ (mem_filter.mpr ⟨inY,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨inY,by rwa [row_unchanged B _ h] at eq⟩)
  have right : T⊆U∪K := by
    intro y hy
    obtain ⟨inY,eq⟩ := mem_filter.mp hy
    by_cases h : x∈H y
    · exact mem_union_right _ (mem_filter.mpr ⟨inY,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨inY,by rwa [row_unchanged B _ h]⟩)
  have a : (U.card:ℝ)≤T.card+K.card := by exact_mod_cast (card_le_card left).trans (card_union_le ..)
  have b : (T.card:ℝ)≤U.card+K.card := by exact_mod_cast (card_le_card right).trans (card_union_le ..)
  change |(U.card:ℝ)-T.card|≤K.card
  rw [abs_le];constructor <;> linarith

theorem exchange_bound (E : Finset V) (Y : Finset W) (H : W→Finset V) {c : ℕ}
    (degree : ∀ x∈E,(column Y H x).card≤c) (b j : ℕ) :
    swap_bound E b (fun B => statistic Y H B j) (2*(c:ℝ)) := by
  intro B _ _ x hx y hy
  have left := insert_loss Y H B x j
  have right := insert_loss Y H B y j
  have dx : ((column Y H x).card:ℝ)≤c := by exact_mod_cast degree x (mem_sdiff.mp hx).1
  have dy : ((column Y H y).card:ℝ)≤c := by exact_mod_cast degree y (mem_sdiff.mp hy).1
  have tri := abs_sub_le (statistic Y H (insert x B) j) (statistic Y H B j) (statistic Y H (insert y B) j)
  rw [abs_sub_comm (statistic Y H B j)] at tri
  linarith

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.column
#print axioms Green51CrossSumProfiles.rows
#print axioms Green51CrossSumProfiles.statistic
#print axioms Green51CrossSumProfiles.row_unchanged
#print axioms Green51CrossSumProfiles.insert_loss
#print axioms Green51CrossSumProfiles.exchange_bound
