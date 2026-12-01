import Green51PhysicalOneRowRepair

/-! # Recovering every surviving label from a physical graph correction -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51RandomCubicWindow Green51PowerOrbitOptima
open Green51AdaptiveShearRepair Green51LabelledOmissions
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem lift_detects {j : ℕ} (h : Kˣ) (t : K) (S : Finset (K×K)) :
    ((h:K),t*(h:K)^3)∈liftCells K j S ↔ ((h:K)^j,t)∈S := by
  simp [liftCells,h.ne_zero]

theorem equal_of_equal_lifts {j : ℕ} {S T : Finset (K×K)} (s : S ⊆ cells K j) (t : T ⊆ cells K j)
    (eq : liftCells K j S=liftCells K j T) : S=T := by
  classical
  ext ⟨x,y⟩
  by_cases hx : x∈orbit K j
  · obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    rw [←lift_detects h y S,eq,lift_detects]
  · have outside : (x,y)∉cells K j := fun h => hx (mem_product.mp h).1
    exact iff_of_false (fun h => outside (s h)) (fun h => outside (t h))

theorem label_choice_of_shatters {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) (shatter : shatters m e z v) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K d) w v
    ∀ T ⊆ S,∃ b : K,∀ p∈S,(Algebra.trace F K (b*p.1+p.2)=w ↔ p∈T) := by
  classical
  dsimp only
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  have sub : S ⊆ cells K d := fun p hp => ((row_label_test _ _ _ p).mp hp).1
  intro T incl
  obtain ⟨b,hb⟩ := shatter 1 T incl
  have eq := (one_row_identity hm dim z e v 1 b 0).symm.trans (hb 0)
  have same := equal_of_equal_lifts ((filter_subset _ _).trans sub) (incl.trans sub) eq
  refine ⟨b,?_⟩
  intro p hp
  change p∈S at hp
  have hit := iff_of_eq (congrArg (fun R => p∈R) same)
  simpa only [Units.val_one,div_one,mem_filter,hp,true_and] using hit

end Green51RepairCapacity

#print axioms Green51RepairCapacity.lift_detects
#print axioms Green51RepairCapacity.equal_of_equal_lifts
#print axioms Green51RepairCapacity.label_choice_of_shatters
