import Green19AllDirectionCollisions

/-! Equality models from complete mappings of a finite quotient. -/

open Finset Green19FiniteWedgeCounts Green19AllDirectionCollisions Green19TripartiteHoleClosure

namespace Green19QuotientTransversalCounts

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

def cells (φ : G →+ Q) (σ : Q → Q) (x y : G) : Prop := φ y=σ (φ x)

theorem symbol_row (φ : G →+ Q) (σ : Q → Q) (x z : G) :
    rowEdge (cells φ σ) x z ↔ φ z=φ x+σ (φ x) := by
  unfold rowEdge cells
  rw [map_sub,sub_eq_iff_eq_add,add_comm (σ (φ x))]

theorem closed (φ : G →+ Q) (σ : Q → Q) (hi : Function.Injective σ)
    (hs : Function.Injective (fun x => x+σ x)) : Closed (cells φ σ) := by
  intro x y z
  rw [symbol_row]
  change (_ → _ → φ y=σ (φ (z-y))) ∧ (_ → φ y=σ (φ (z-y)) → _) ∧
    (_ → φ y=σ (φ (z-y)) → _)
  simp only [map_sub,cells]
  refine ⟨?_,?_,?_⟩
  · intro p q
    rw [q,← p,add_sub_cancel_right]
    exact p
  · intro p r
    have a := hi (p.symm.trans r)
    rw [← p]
    abel_nf at a ⊢
    linear_combination (norm := abel) -a
  · intro q r
    have a : φ x+σ (φ x)=(φ z-φ y)+σ (φ z-φ y) := by rw [← q,← r]; abel
    have b := hs a
    exact r.trans (congrArg σ b.symm)

variable [Fintype G]

noncomputable def multiplicity (φ : G →+ Q) (t : Q) : ℤ := ∑ x, bit (φ x=t)

theorem uniform (φ : G →+ Q) (hf : Function.Surjective φ) (q t : Q) :
    multiplicity φ q=multiplicity φ t := by
  obtain ⟨a,ha⟩ := hf (t-q)
  unfold multiplicity
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight,map_add,ha]
  congr 1
  exact propext (by constructor <;> intro h <;> linear_combination (norm := abel) h)

theorem lines (φ : G →+ Q) (hf : Function.Surjective φ) (σ : Q → Q)
    (hi : Function.Bijective σ) (hs : Function.Bijective (fun x => x+σ x)) :
    (∀ x, row (cells φ σ) x=multiplicity φ 0) ∧
    (∀ y, col (cells φ σ) y=multiplicity φ 0) ∧
    (∀ z, diag (cells φ σ) z=multiplicity φ 0) := by
  refine ⟨fun x => uniform φ hf _ _,?_,?_⟩
  · intro y
    obtain ⟨t,ht⟩ := hi.surjective (φ y)
    rw [← uniform φ hf t 0]
    unfold col cells multiplicity
    apply sum_congr rfl
    intro x _
    rw [← ht]
    congr 1
    exact propext ⟨fun h => (hi.injective h).symm,fun h => congrArg σ h.symm⟩
  · intro z
    obtain ⟨t,ht⟩ := hs.surjective (φ z)
    rw [← uniform φ hf t 0]
    unfold Green19AllDirectionCollisions.diag multiplicity
    apply sum_congr rfl
    intro x _
    rw [symbol_row,← ht]
    congr 1
    exact propext ⟨fun h => (hs.injective h).symm,fun h => congrArg (fun x => x+σ x) h.symm⟩

end Green19QuotientTransversalCounts
