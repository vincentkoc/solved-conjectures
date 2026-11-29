import ThetaSignedRowRemainder

/-! Exact identification of the selected even rows with the canonical prime theta sum. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaEvenRowTransfer
open ThetaDiagonal (U rep oddReps)
open ThetaRationalRows ThetaRationalRowLabels ThetaSignedRowRemainder

theorem reindex {p : ℕ} [Fact p.Prime] (hp : p%2=1) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) : ∑ a ∈ oddReps p, f (p-rep a) = ∑ h ∈ evenRows p, f h := by
  apply sum_bij (fun a _ => p-rep a)
  · intro a ha
    have ho : rep a%2=1 := (mem_filter.mp ha).2
    have hl : rep a<p := ZMod.val_lt _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega)⟩
  · intro a _ b _ he
    have h₁ : rep a<p := ZMod.val_lt _
    have h₂ : rep b<p := ZMod.val_lt _
    exact Units.ext (ZMod.val_injective _ (show rep a=rep b by omega))
  · intro h hh
    obtain ⟨hr,he⟩ := mem_filter.mp hh
    obtain ⟨hl,hp'⟩ := mem_Ico.mp hr
    have hmod := Nat.even_iff.mp he
    have h₁ : 0<p-h := by omega
    have h₂ : p-h<p := by omega
    let a := ZMod.unitOfCoprime (p-h) (small_coprime Fact.out h₁ h₂)
    have ha : rep a=p-h := ZMod.val_natCast_of_lt h₂
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [ha]; omega⟩,by rw [ha]; omega⟩
  · intros; rfl

theorem original {p : ℕ} [Fact p.Prime] (hp : p%2=1) :
    S p = ∑ h ∈ evenRows p, S' h p := by
  rw [S_eq_sum_rows hp,← reindex hp]
  exact sum_congr rfl (fun a ha => row_eq_S' hp ha)

theorem signed_difference {p : ℕ} [Fact p.Prime] (hp : p%2=1) (F : ℕ → ℝ) :
    variation p 1 F - variation p 0 F = (∑ h ∈ evenRows p, F h) - (S p : ℝ) := by
  rw [original hp,Int.cast_sum,← sum_sub_distrib]
  unfold variation
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  simp only [excess,if_true,zero_ne_one,if_false]
  rcases le_total (F h) (S' h p : ℝ) with h₁ | h₁
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring

#print axioms original
#print axioms signed_difference
end Arxiv.«2501.03234».ThetaEvenRowTransfer
