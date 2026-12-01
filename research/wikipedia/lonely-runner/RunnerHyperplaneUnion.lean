import RunnerRelationShell
import RunnerDistinctBox

/-! A short relation cuts out few speed tuples, uniformly in the relation length. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

theorem one_shell {k A N : ℕ} (i : Fin (k+2)) (ha : 1≤A) (hu : A≤N) :
    ((shell i A).biUnion (plane N)).card≤2*3^(k+1)*A^k*(2*N)^(k+1) := by
  classical
  refine Nat.le_of_mul_le_mul_left (show A*_≤A*_ from ?_) ha
  have hs := scaled_union (shell i A) (plane N) A ((2*N)^(k+1)) (fun b hb =>
    plane_scaled_count b i (shell_info hb).1 (shell_info hb).2 ha hu)
  have hb : 2*A+1≤3*A := by omega
  calc
    _ ≤ _ := hs
    _ ≤ (2*(2*A+1)^(k+1))*(2*N)^(k+1) := Nat.mul_le_mul_right _ (shell_card i)
    _ ≤ (2*(3*A)^(k+1))*(2*N)^(k+1) := by gcongr
    _ = _ := by rw [mul_pow,pow_succ A]; ring

noncomputable def relationBoxes (k N M : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (box k N).filter (fun v => ¬separated (fun i => (v i:ℤ)) M)

theorem relation_count {k N M : ℕ} (hcap : 2*M≤N) :
    (relationBoxes (k+2) N M).card ≤ (k+2)*2*3^(k+1)*(2*M)^(k+1)*(2*N)^(k+1) := by
  classical
  let S (i : Fin (k+2)) (A : ℕ) := (shell i A).biUnion (plane N)
  have cover : relationBoxes (k+2) N M ⊆ univ.biUnion (fun i => (Icc 1 (2*M)).biUnion (S i)) := by
    intro v hv
    obtain ⟨hbox,h⟩ := mem_filter.mp hv
    obtain ⟨A,hA,i,b,hb,he⟩ := relation_cover v hbox h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨A,hA,mem_biUnion.mpr ⟨b,hb,he⟩⟩⟩
  let C := 2*3^(k+1)*(2*M)^k*(2*N)^(k+1)
  have hsmall (i) (A) (hA : A∈Icc 1 (2*M)) : (S i A).card≤C := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hA
    apply (one_shell i ha (hb.trans hcap)).trans
    dsimp [C]
    gcongr
  have hbig (i) : ((Icc 1 (2*M)).biUnion (S i)).card≤(2*M)*C := by
    calc
      _ ≤ ∑ A∈Icc 1 (2*M),(S i A).card := card_biUnion_le
      _ ≤ ∑ _A∈Icc 1 (2*M),C := sum_le_sum (hsmall i)
      _ = _ := by simp
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ i : Fin (k+2), ((Icc 1 (2*M)).biUnion (S i)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin (k+2),(2*M)*C := sum_le_sum fun i _ => hbig i
    _ = _ := by simp [C,pow_succ (2*M)]; ring

theorem relation_count_all {k N M : ℕ} :
    (relationBoxes (k+2) N M).card ≤ (k+2)*2*3^(k+1)*(2*M)^(k+1)*(2*N)^(k+1) := by
  classical
  by_cases h : 2*M≤N
  · exact relation_count h
  have hb : (relationBoxes (k+2) N M).card≤N^(k+2) := by
    rw [← box_card]
    exact card_le_card (filter_subset _ _)
  apply hb.trans
  have hm : N≤(2*M)^(k+1) := (by omega : N≤2*M).trans
    (le_self_pow₀ (by omega) (by omega))
  have hc : 0<(k+2)*2*3^(k+1) := by positivity
  calc
    _ = 1*N*N^(k+1) := by rw [pow_succ N (k+1)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hc hm) (Nat.pow_le_pow_left (by omega) _)

#print axioms LonelyRunnerConjecture.HalfScale.one_shell
#print axioms LonelyRunnerConjecture.HalfScale.relation_count_all

end LonelyRunnerConjecture.HalfScale
