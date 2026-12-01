import Green51SparseOrbitPairDecay

/-! # Shifted pair counts in the trace test cells -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerOrbitOptima
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem cell_pairs (D : Finset K) (a : K×K) :
    (((((D ×ˢ (univ : Finset K)) ×ˢ (D ×ˢ univ))).filter
      (fun w => w.1+w.2+a∈D ×ˢ univ)).card:ℤ) =
      (Fintype.card K:ℤ)^2*tripleCount D a.1 := by
  classical
  rw [card_filter,triple_indicator]
  push_cast
  simp only [sum_product,mem_product,mem_univ,and_true,Prod.fst_add,Prod.snd_add,
    sum_const,card_univ,nsmul_eq_mul]
  simp only [mul_sum,sq,mul_assoc]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s:=univ) (t:=D)]
  apply sum_congr rfl
  intro y _
  by_cases h : x+y+a.1∈D <;> simp [h]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.cell_pairs
