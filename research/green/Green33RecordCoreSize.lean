import Green33WeightedRepairFrontier

/-! Every certificate at the 18/sqrt(130) benchmark has at least three
distinct long or unit sites, including at small cyclic orders. -/
open Finset
open scoped Pointwise
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

theorem record_core_three (A L : Finset (ZMod M)) (nonempty : A.Nonempty) (b d : ZMod M → ℕ)
    (base : ∀ a∈A,1≤b a) (pos : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a)
    (record : 65*(certificateCost A L b d)^2≤162*(M:ℝ)) :
    3≤(A∪unitSites L d).card := by
  let B := A∪unitSites L d
  change 3≤B.card
  by_contra! small
  have into : coreRows A L d ⊆ B+B := by
    intro z hz
    rcases mem_union.mp hz with old|mixed
    · obtain ⟨a,ha,c,hc,_,eq⟩ := mem_strictSums.mp old
      exact mem_add.mpr ⟨a,mem_union_left _ ha,c,mem_union_left _ hc,eq⟩
    · obtain ⟨a,ha,c,hc,eq⟩ := mem_add.mp mixed
      exact mem_add.mpr ⟨a,mem_union_left _ ha,c,mem_union_right _ hc,eq⟩
  have strict : (strictSums B).card ≤ B.card.choose 2 := card_image_le.trans_eq (card_powersetCard ..)
  have chooseBound : B.card.choose 2≤1 := by
    have h := Nat.choose_le_choose 2 (show B.card≤2 by omega)
    exact h.trans (by decide : (2:ℕ).choose 2≤1)
  have cap := (card_le_card into).trans (diagonal_loss B).2
  have cutoff := near_record_core A L nonempty b d base pos cover record
  have total := card_add_card_compl (coreRows A L d)
  rw [ZMod.card] at total
  have size : M.val≤3 := by omega
  have full : (coreRows A L d).card=M.val := by omega
  let k := A.card+(unitSites L d).card
  have capacity : 2*M.val<k^2 := full ▸ core_capacity A L d nonempty
  obtain ⟨budget,_,_⟩ := frontier_bounds A L b d base pos cover
  have lower : (k:ℝ)≤certificateCost A L b d := by simpa [k] using budget
  have square := mul_self_le_mul_self (by positivity : 0≤(k:ℝ)) lower
  have limit : 65*k^2≤162*M.val := by
    exact_mod_cast (by nlinarith only [square,record] : 65*(k:ℝ)^2≤162*(M.val:ℝ))
  have tiny : k≤2 := by
    by_contra! ge
    have h := Nat.mul_self_le_mul_self (show 3≤k by omega)
    nlinarith only [h,limit,size]
  have impossible (v s : ℕ) (cs : 2*s<v^2) (ct : 65*v^2≤162*s) (vc : v≤2) : False := by
    interval_cases v <;> simp only [Nat.reducePow,Nat.reduceMul] at cs ct <;> omega
  exact impossible k M.val capacity limit tiny

#print axioms record_core_three
end Green33WeightedFrontier
