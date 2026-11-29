import Erdos722QuadraticSublineTradeoff
import Erdos722SublineRefinementModels
import Erdos722QuadraticCriticalWitness

/-! # Five-point Steiner families at a tunable intersection fraction -/
namespace Erdos722.BlockRefinements
open Finset Erdos722.RefinementPacking
noncomputable section

/-- The same family meets the cardinality and all-permutation intersection bounds. -/
theorem quadratic_tilted_packing (d k a : ℕ) (ha : 1≤a) (ak : a≤k) (fit : 16*2^k≤d) :
    let q : ℕ := 4^d
    let v := q^2+1
    ∃ F : Finset (Finset (Finset (Fin v))),
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∃ H∈F,∃ K∈F,H≠K ∧ (1/(((q-2).choose 2:ℕ):ℝ))*H.card<((H∩K).card:ℝ)) ∧
      (∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm (Fin v),
        ((H∩relabel g K).card:ℝ)<tiltedOverlap d k a*H.card) ∧ 2^(16*a*d*q^2)≤F.card := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have p : 0<2^k := pow_pos (by decide) _
  obtain ⟨M⟩ := subline_model 2 2 d 2 (by decide) (by omega) (by decide) (by decide)
  change Model (Fin ((4^d)^2+1)) 3 5 (4^d+1) at M
  obtain ⟨F,sep,many⟩ := tilted_model_family d k a ha ak fit M
  have d1 : 1≤d := by omega
  have q6 : 6≤(4^d:ℕ) := by
    have d2 : 2≤d := by omega
    exact le_trans (by decide : 6≤4^2) (Nat.pow_le_pow_right (by decide) d2)
  have supported (H) (h : H∈F) : H.IsBlockDesign 3 5 ∧ H⊆M.pool := by
    obtain ⟨w,eq⟩ := (sep.1 H h).2
    exact ⟨(sep.1 H h).1,eq ▸ M.blocks_in_pool w⟩
  have big := (quadratic_size_above_pool (q:=4^d) (by omega) d1 ha).trans_le many
  refine ⟨F,?_,quadratic_critical_witness q6 M F supported big,?_,many⟩
  · intro H hH
    have design := (sep.1 H hH).1
    exact ⟨design,by simpa only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] using design_size design⟩
  · intro H hH K hK ne g
    obtain ⟨w,eq⟩ := (sep.1 H hH).2
    rw [show H.card=M.master.card*M.pattern.card from eq ▸ M.size w,Nat.cast_mul]
    exact sep.2 H hH K hK ne g

#print axioms quadratic_tilted_packing
end
end Erdos722.BlockRefinements
