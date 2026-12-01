import Green51RandomShearSubspaceCounts

/-! # critical problem inclusion-exclusion for prescribed cubic coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

theorem intersection_mem {X Y : Type*} [Fintype Y] [DecidableEq Y] (C : X → Finset Y)
    (b : Y) (D : Finset X) : b∈D.inf C ↔ ∀ x∈D,b∈C x := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert x D hx ih => simp [ih]

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

noncomputable def hit (u : I → K) (V : Submodule F (I → F)) (x : K) : Finset (I → K) :=
  univ.filter (fun b => reciprocalMap u b x∈V)

noncomputable def clean (u : I → K) (V : Submodule F (I → F)) (D : Finset K) : Finset (I → K) :=
  univ.filter (fun b => ∀ x∈D,reciprocalMap u b x∉V)

theorem intersection_count (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F)) (D : Finset K) :
    ((D.inf (hit u V)).card:ℚ) / Fintype.card (I → K) =
      (2:ℚ)^(-(Module.finrank F (Submodule.span F (D : Set K))*Module.finrank F ((I → F) ⧸ V) : ℕ) : ℤ) := by
  classical
  have eq : D.inf (hit u V) = univ.filter (fun b : I → K => ∀ x∈D,reciprocalMap u b x∈V) := by
    ext b
    simp [intersection_mem,hit]
  rw [eq]
  have count := subset_sample u nu D V
  have cast : (((univ.filter (fun b : I → K => ∀ x∈D,reciprocalMap u b x∈V)).card:ℕ):ℚ) *
      (2:ℚ)^(Module.finrank F (Submodule.span F (D : Set K))*Module.finrank F ((I → F) ⧸ V))=
      Fintype.card (I → K) := by exact_mod_cast count
  rw [zpow_neg,zpow_natCast]
  have positive : (Fintype.card (I → K):ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := I → K))
  field_simp
  exact cast

theorem critical_sum (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F)) (D : Finset K) :
    ((clean u V D).card:ℚ) / Fintype.card (I → K) =
      ∑ T∈D.powerset,(-1:ℚ)^T.card *
        (2:ℚ)^(-(Module.finrank F (Submodule.span F (T : Set K))*Module.finrank F ((I → F) ⧸ V) : ℕ) : ℤ) := by
  classical
  have eq : clean u V D=D.inf (fun x => (hit u V x)ᶜ) := by
    ext b
    simp [clean,intersection_mem,hit]
  have raw := inclusion_exclusion_card_inf_compl D (hit u V)
  have cast : ((D.inf (fun x => (hit u V x)ᶜ)).card:ℚ)=∑ T∈D.powerset,(-1:ℚ)^T.card*((T.inf (hit u V)).card:ℚ) := by
    exact_mod_cast raw
  rw [eq,cast,Finset.sum_div]
  apply sum_congr rfl
  intro T hT
  rw [mul_div_assoc,intersection_count u nu V T]

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.intersection_mem
#print axioms Green51RandomFrobeniusShears.intersection_count
#print axioms Green51RandomFrobeniusShears.critical_sum
