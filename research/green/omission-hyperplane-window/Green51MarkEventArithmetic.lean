import Green51BernoulliMarkProducts

/-! # Indicator probabilities on a Bernoulli subset -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green39WeightedSubsetAverage
open scoped Classical
variable {X : Type*}

noncomputable def prob (p : ℝ) (T : Finset X) (P : Finset X → Prop) : ℝ :=
  expect p T (fun D => if P D then 1 else 0)

theorem prob_mono {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Finset X) {P Q : Finset X → Prop}
    (h : ∀ D⊆T, P D → Q D) : prob p T P≤prob p T Q := by
  apply avg_mono lo (sub_nonneg.mpr hi)
  intro D hd
  by_cases hp : P D
  · simp [hp,h D hd hp]
  · simp [hp]; split <;> norm_num

theorem prob_unit {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Finset X) (P : Finset X → Prop) :
    0≤prob p T P ∧ prob p T P≤1 := by
  constructor
  · rw [←expect_const p T 0]
    exact avg_mono lo (sub_nonneg.mpr hi) T fun D _ => by split <;> norm_num
  · rw [←expect_const p T 1]
    exact avg_mono lo (sub_nonneg.mpr hi) T fun D _ => by split <;> norm_num

theorem prob_union {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Finset X) (P Q : Finset X → Prop) :
    prob p T (fun D => P D ∨ Q D)≤prob p T P+prob p T Q := by
  unfold prob
  rw [←expect_add]
  apply avg_mono lo (sub_nonneg.mpr hi)
  intro D _
  by_cases hp : P D <;> by_cases hq : Q D <;> simp [hp,hq] <;> norm_num

theorem prob_not (p : ℝ) (T : Finset X) (P : Finset X → Prop) :
    prob p T (fun D => ¬P D)=1-prob p T P := by
  classical
  have h := expect_mix p T 1 (-1) (fun _ => 1) (fun D => if P D then (1:ℝ) else 0)
  rw [expect_const] at h
  calc _ = expect p T (fun D => 1*1+-1*(if P D then (1:ℝ) else 0)) := by
             apply expect_congr_on
             intro D _
             by_cases hh : P D <;> simp [hh]
       _ = _ := by dsimp [prob] at *; linarith

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.prob_mono
#print axioms Green51OmissionHyperplaneWindow.prob_unit
#print axioms Green51OmissionHyperplaneWindow.prob_union
#print axioms Green51OmissionHyperplaneWindow.prob_not
