import Green33AlgebraicSquareSeparation
import Mathlib

/-! Count near-integral affine values when two sufficiently late witnesses
of the same pattern cannot occur in the same block. -/
namespace Green33SquareRootSieve
open Finset Filter
open scoped Classical Topology

def nearInteger (T U:ℂ) (W:ℝ) (v:ℕ):Prop :=
  ∃ z:ℤ,‖(z:ℂ)-v*T-U‖ ≤ W/v

private theorem steps (T U:ℂ) (W:ℝ) (wn:0 ≤ W) (ti:IsIntegral ℤ T) (ui:IsIntegral ℤ (U-1/2))
    {h:ℕ} (hp:0 < h) : ∀ᶠ v:ℕ in atTop,¬(nearInteger T U W v ∧ nearInteger T U W (v+h)) := by
  obtain ⟨δ,pos,far⟩:=fixed_separation ti ui h hp
  have beyond:∀ᶠ v:ℕ in atTop,W/δ < (v:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [beyond,eventually_ge_atTop 1] with v big vp
  rintro ⟨⟨z,hz⟩,⟨y,hy⟩⟩
  have vpos:0 < (v:ℝ) := by exact_mod_cast vp
  have rhs:(W/(v:ℝ)) < δ := (div_lt_iff₀ vpos).mpr <| by linarith only [(div_lt_iff₀ pos).mp big]
  have more:(v:ℝ) ≤ ((v+h:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right v h
  have shr:W/((v+h:ℕ):ℝ) ≤ W/v := div_le_div_of_nonneg_left wn vpos more
  exact (not_lt_of_ge (far v z y)) (max_lt (hz.trans_lt rhs) (hy.trans_lt (shr.trans_lt rhs)))

/-- For any block width D, a sufficiently late block contains at most one
near-integral index. The initial loss is fixed independently of the range. -/
theorem block_count (T U:ℂ) (W:ℝ) (wn:0 ≤ W) (ti:IsIntegral ℤ T) (ui:IsIntegral ℤ (U-1/2))
    (D:ℕ) (dp:0 < D) :
    ∃ N:ℕ,∀ V b:ℕ,((range V).filter (fun i=>nearInteger T U W (i+b))).card ≤ N+V/D+1 := by
  classical
  have tail:∀ᶠ v:ℕ in atTop,∀ h∈Icc 1 D,¬(nearInteger T U W v ∧ nearInteger T U W (v+h)) :=
    (eventually_all_finset _).mpr (fun h mem=>steps T U W wn ti ui (mem_Icc.mp mem).1)
  obtain ⟨N,large⟩:=eventually_atTop.mp tail
  refine ⟨N,fun V b=>?_⟩
  let B:=(range V).filter (fun v=>N ≤ v+b ∧ nearInteger T U W (v+b))
  have atMost:B.card ≤ V/D+1 := by
    rw [←card_range (V/D+1)]
    apply card_le_card_of_injOn (fun v:ℕ=>v/D)
    · intro v hv
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hv).1).le))
    · intro v hv u hu same
      change v/D=u/D at same
      have impossible {i j:ℕ} (hi:i∈B) (hj:j∈B) (eq:i/D=j/D) (lt:i < j) : False := by
        obtain ⟨_,lo,mem⟩:=mem_filter.mp hi
        have hi':=Nat.mod_add_div i D
        have hj':=Nat.mod_add_div j D
        rw [eq] at hi'
        have rem:=Nat.mod_lt j dp
        have nd:j-i∈Icc 1 D:=mem_Icc.mpr (by omega)
        exact large (i+b) lo (j-i) nd ⟨mem,(by rw [show i+b+(j-i)=j+b by omega];exact (mem_filter.mp hj).2.2)⟩
      exact le_antisymm (le_of_not_gt (impossible hu hv same.symm)) (le_of_not_gt (impossible hv hu same))
  have sub:(range V).filter (fun i=>nearInteger T U W (i+b)) ⊆ (range N)∪B := by
    intro v hv
    by_cases early:v+b < N
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hv).1,le_of_not_gt early,(mem_filter.mp hv).2⟩)
  have card:= (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at card;omega

#print axioms block_count
end Green33SquareRootSieve
