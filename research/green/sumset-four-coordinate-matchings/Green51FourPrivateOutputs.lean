import Green51PrivateBiasBalance

/-! # Counting the four output bits of a private matching -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching
open scoped BigOperators symmDiff
namespace Green51MatchingParityExtremum

variable {β : Type*} [DecidableEq β]

def fourWeight (f : Fin 4 → Bool) : ℕ :=
  (f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat

theorem four_count (P U : Finset β) (σ : Fin 4 ≃ (↑P : Type _)) (sub : U ⊆ P) :
    U.card = fourWeight (fun i => decide ((σ i).val ∈ U)) := by
  classical
  let f (z : β) : ℕ := if z∈U then 1 else 0
  have r : ∑ i : Fin 4, f (σ i).val = ∑ z∈P, f z :=
    (σ.sum_comp (fun z => f z.val)).trans (sum_attach P f)
  have w : ∀ n : Prop, ∀ [Decidable n], (decide n).toNat = (if n then 1 else 0) := by
    intro n _; by_cases h : n <;> simp [h]
  rw [show U.card = ∑ z∈P, f z by simp [f,filter_mem_eq_inter,inter_eq_right.mpr sub],←r]
  simp only [fourWeight,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,w,f,add_assoc]
  rfl

private theorem read_insert (Q : Edge → Finset β) (z : β) (e : Edge) (M : Finset Edge) (outside : e∉M) :
    decide (z∈bits Q (insert e M)) = (decide (z∈Q e) ^^ decide (z∈bits Q M)) := by
  rw [show bits Q (insert e M) = Q e ∆ bits Q M from fold_insert outside]
  by_cases he : z∈Q e <;> by_cases hm : z∈bits Q M <;> simp [mem_symmDiff,he,hm]

theorem read_single (Q : Edge → Finset β) (z : β) (e : Edge) :
    decide (z∈bits Q {e}) = decide (z∈Q e) := by
  rw [bits,fold_singleton]
  by_cases h : z∈Q e <;> simp [mem_symmDiff,h]

theorem read_pair (Q : Edge → Finset β) (z : β) {e f : Edge} (ne : e≠f) :
    decide (z∈bits Q {e,f}) = (decide (z∈Q e) ^^ decide (z∈Q f)) := by
  rw [read_insert Q z e {f} (by simpa using ne),read_single]

theorem read_triple (Q : Edge → Finset β) (z : β) {e f g : Edge} (ef : e≠f) (eg : e≠g) (fg : f≠g) :
    decide (z∈bits Q {e,f,g}) = (decide (z∈Q e) ^^ decide (z∈Q f) ^^ decide (z∈Q g)) := by
  rw [read_insert Q z e {f,g} (by simp [ef,eg]),read_pair Q z fg,Bool.xor_assoc]

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.four_count
#print axioms Green51MatchingParityExtremum.read_single
#print axioms Green51MatchingParityExtremum.read_pair
#print axioms Green51MatchingParityExtremum.read_triple
