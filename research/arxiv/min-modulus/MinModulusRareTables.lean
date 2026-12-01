import MinModulusGeometricColumns

/-! Exponentially few row-sum tables omit one of the bounded column patterns. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset

def Rich {r n : ℕ} (T : Table r n) : Prop :=
  ∀ a : Column r n, (∀ i, (a i).val ≤ 3) → ∃ j, T j = a

noncomputable def poor (r n : ℕ) : Finset (Table r n) := by
  classical exact univ.filter fun T => Balanced T ∧ ¬ Rich T

def deviations {r n p : ℕ} (T : Table r n) (i : Fin r) (j : Fin n) : ZMod p :=
  ((T j i).val : ZMod p) - 1

theorem rich_patterns {r n p : ℕ} (hn : 3 ≤ n) {T : Table r n} (h : Rich T) :
    GoodColumns (deviations (p:=p) T) := by
  have small (i : Fin r) (a : ℕ) (ha : a ≤ 3) :
      ∃ k, ∀ j, deviations (p:=p) T j k = if j = i then (a : ZMod p)-1 else 0 := by
    let v : Column r n := fun j => if j = i then ⟨a, by omega⟩ else ⟨1, by omega⟩
    obtain ⟨k,hk⟩ := h v (by intro j; by_cases e : j=i <;> simp [v,e,ha])
    refine ⟨k, fun j => ?_⟩
    by_cases e : j=i <;> simp [deviations,hk,v,e]
  constructor
  · intro i a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · convert small i 2 (by decide) using 1 <;> push_cast <;> ring_nf
    · simpa using small i 0 (by decide)
    · convert small i 3 (by decide) using 1 <;> push_cast <;> ring_nf
  · let z : Column r n := fun _ => ⟨0,by omega⟩
    obtain ⟨k,hk⟩ := h z (by simp [z])
    exact ⟨k, fun i => by simp [deviations,hk,z]⟩

theorem poor_bound (r n : ℕ) :
    ((poor r n).card : ℝ) * (1/2 : ℝ)^(2*n*r) ≤
      ((n+1 : ℕ) : ℝ)^r * (1-(1/2 : ℝ)^(4*r))^n := by
  classical
  let S : Finset (Column r n) := univ.filter fun a => ∀ i, (a i).val ≤ 3
  have sub : poor r n ⊆ S.biUnion missed := by
    intro T hT
    obtain ⟨hb,hp⟩ := (mem_filter.mp (show T ∈ univ.filter _ from hT)).2
    simp only [Rich, not_forall, not_exists] at hp
    obtain ⟨a,ha,miss⟩ := hp
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb,miss⟩⟩
  have count : (poor r n).card ≤ ∑ a ∈ S, (missed a).card :=
    (card_le_card sub).trans card_biUnion_le
  have coeff : (0 : ℝ) ≤ (1/2 : ℝ)^(2*n*r) := by positivity
  have loss : (0 : ℝ) ≤ (1-(1/2 : ℝ)^(4*r))^n :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _
  have card : S.card ≤ (n+1)^r := by simpa [Column] using card_le_univ S
  calc
    _ ≤ (∑ a ∈ S, ((missed a).card : ℝ)) * (1/2 : ℝ)^(2*n*r) := by
      apply mul_le_mul_of_nonneg_right _ coeff
      exact_mod_cast count
    _ = _ := sum_mul ..
    _ ≤ ∑ _a ∈ S, (1-(1/2 : ℝ)^(4*r))^n :=
      sum_le_sum fun a ha => missed_bound a (mem_filter.mp ha).2
    _ = (S.card : ℝ) * (1-(1/2 : ℝ)^(4*r))^n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) loss

#print axioms Arxiv.«2607.08366».CriticalProfiles.rich_patterns
#print axioms Arxiv.«2607.08366».CriticalProfiles.poor_bound

end Arxiv.«2607.08366».CriticalProfiles
