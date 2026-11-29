import Mathlib.Tactic

/-! A finite counting form of the asymmetric lopsided local lemma. The
avoidance count can be unnormalised. Charges also handle events of different sizes. -/
namespace Erdos722.SubsystemPacking
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

private theorem telescoping {f : Finset I → ℝ} (mono : Antitone f) {p : I → ℝ}
    (pos : ∀ i,0≤p i) {n : ℕ}
    (step : ∀ A : Finset I, A.card<n → ∀ i∉A, f A-f (insert i A)≤2*p i*f A)
    {T S : Finset I} (sub : T⊆S) (size : S.card≤n) :
    f T-f S ≤ (∑ i∈S\T,2*p i)*f T := by
  have grow (W : Finset I) : W⊆S\T → f T-f (T∪W) ≤ (∑ i∈W,2*p i)*f T := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert i W fresh ih =>
      intro inc
      have mem := mem_sdiff.mp (inc (mem_insert_self i W))
      have subW : W⊆S\T := (subset_insert i W).trans inc
      have inside : T∪W⊆S := union_subset sub (subW.trans sdiff_subset)
      have away : i∉T∪W := by simp [mem.2,fresh]
      have strict : T∪W ⊂ S := lt_of_le_of_ne inside (fun eq => away (eq ▸ mem.1))
      have cost := step (T∪W) ((card_lt_card strict).trans_le size) i away
      have upper := mul_le_mul_of_nonneg_left
        (mono (show T⊆T∪W from subset_union_left)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (pos i))
      rw [union_insert,sum_insert fresh,add_mul]
      linarith only [ih subW,cost,upper]
  simpa only [union_sdiff_of_subset sub] using grow (S\T) Subset.rfl

/-- Every finite set of events can be avoided when remote conditioning costs
at most the event weight and the sum of nearby charges is small. -/
theorem lopsided_avoidance (f : Finset I → ℝ) (N : I → Finset I) (p : I → ℝ)
    (empty : 0<f ∅) (nonneg : ∀ S,0≤f S) (mono : Antitone f)
    (pos : ∀ i,0≤p i) (small : ∀ i,2*p i<1)
    (near : ∀ i, (∑ j∈N i,2*p j)≤1/2)
    (remote : ∀ S i, i∉S → f S-f (insert i S)≤p i*f (S\N i))
    (S : Finset I) : 0<f S := by
  have step (n : ℕ) : ∀ A : Finset I,A.card=n → ∀ i∉A, f A-f (insert i A)≤2*p i*f A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A size i outside
      let T := A\N i
      have used := telescoping mono pos (n:=n) (fun B hb j hj => ih _ hb B rfl j hj)
        (T:=T) (S:=A) sdiff_subset size.le
      have part : A\T⊆N i := by
        intro j hj
        by_contra no
        exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,no⟩)
      have mass := (sum_le_sum_of_subset_of_nonneg part (fun j _ _ => mul_nonneg (by norm_num : (0:ℝ)≤2) (pos j))).trans (near i)
      have half := mul_le_mul_of_nonneg_right mass (nonneg T)
      have scale := mul_le_mul_of_nonneg_left (show f T≤2*f A by linarith) (pos i)
      exact (remote A i outside).trans (by dsimp [T] at scale;linarith only [scale])
  induction S using Finset.induction_on with
  | empty => exact empty
  | @insert i A fresh ih =>
    have loss := step A.card A rfl i fresh
    have low := mul_pos (sub_pos.mpr (small i)) ih
    linarith

#print axioms lopsided_avoidance
end
end Erdos722.SubsystemPacking
