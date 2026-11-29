import Green51CubelikeClique
import Green51OptimalFibreDeficits

/-! # Counting the small fibres of a nearly largest root -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
variable {G W : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

theorem few_small_rows {R T : Finset G} {C : Finset (Finset G)}
    (zero : 0 ∈ R) (cap : ∀ B, Good R B → B.card ≤ T.card)
    (minimal : ∀ B, Cover R B → cost T.card C ≤ cost T.card B)
    {A : Finset (W × G)} (rep : Exact R A) :
    (univ.filter (fun w => (rows A w).card < T.card)).card + A.card + cost T.card C ≤
      R.card + Fintype.card W * T.card := by
  classical
  let bad := univ.filter (fun w => (rows A w).card < T.card)
  obtain ⟨J, jsize, bound⟩ := exceptional_rows zero cap minimal rep
  have off : bad \ J ⊆ Jᶜ := fun w hw => mem_compl.mpr (mem_sdiff.mp hw).2
  have many : (bad \ J).card ≤ ∑ w ∈ Jᶜ, (T.card - (rows A w).card) := by
    calc
      _ = ∑ _ ∈ bad \ J, 1 := by simp
      _ ≤ ∑ w ∈ bad \ J, (T.card - (rows A w).card) := by
        apply sum_le_sum
        intro w hw
        have h := (mem_filter.mp (mem_sdiff.mp hw).1).2
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg off (fun _ _ _ => Nat.zero_le _)
  have count : bad.card ≤ (bad \ J).card + J.card := card_le_card_sdiff_add_card
  change bad.card + _ + _ ≤ _
  omega

theorem recover_clique (m n : ℕ) (hm : 2 ≤ m) (room : m+2 ≤ n)
    (R : Finset (Cube m)) (zero : 0 ∈ R) :
    ∃ P : Finset (Cube n × Cube m), Exact R P ∧
      (∀ A : Finset (Cube n × Cube m), Exact R A → A.card ≤ P.card) ∧
      ∀ A : Finset (Cube n × Cube m), Exact R A →
        (univ.filter fun w => (rows A w).card < (SimpleGraph.addCayley (R : Set (Cube m))).cliqueNum).card
          ≤ R.card + (P.card - A.card) := by
  classical
  obtain ⟨T,C,good,cap,_,_,minimal,all⟩ := sharp_cube_maximum m (by omega) R zero
  obtain ⟨P, rep, size, top⟩ := all n ((min_le_right _ _).trans room)
  refine ⟨P, rep, top, fun A hA => ?_⟩
  rw [cayley_maximum zero good cap]
  have le := few_small_rows zero cap minimal hA
  have card : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_fun, F]
  rw [card] at le
  omega
end Green51FibreGraphs

#print axioms Green51FibreGraphs.few_small_rows
#print axioms Green51FibreGraphs.recover_clique
