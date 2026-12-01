import Green51DependentPatternCounts

/-! # Counting injective samples of a finite test set -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {V : Type*}

noncomputable def distinctDraws (D : Finset V) (r : ℕ) : Finset (Fin r → V) :=
  (Fintype.piFinset (fun _ : Fin r => D)).filter Function.Injective

theorem distinct_draws_mem (D : Finset V) {r : ℕ} (x : Fin r → V) :
    x∈distinctDraws D r ↔ (∀ i,x i∈D) ∧ Function.Injective x := by
  classical
  simp only [distinctDraws,mem_filter,Fintype.mem_piFinset]

noncomputable def distinctEquiv (D : Finset V) (r : ℕ) : (Fin r ↪ D) ≃ distinctDraws D r where
  toFun f := ⟨fun i => (f i).1,(distinct_draws_mem _ _).mpr ⟨fun i => (f i).2,
    fun i j h => f.injective (Subtype.ext h)⟩⟩
  invFun x := ⟨fun i => ⟨x.1 i,((distinct_draws_mem _ _).mp x.2).1 i⟩,
    fun _ _ h => ((distinct_draws_mem _ _).mp x.2).2 (congrArg Subtype.val h)⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl

theorem distinct_draw_count (D : Finset V) (r : ℕ) :
    (distinctDraws D r).card=r.factorial*D.card.choose r := by
  have h := Fintype.card_congr (distinctEquiv D r)
  simpa only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose] using h.symm

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.distinctDraws
#print axioms Green51SparseOrbitCounts.distinct_draws_mem
#print axioms Green51SparseOrbitCounts.distinctEquiv
#print axioms Green51SparseOrbitCounts.distinct_draw_count
