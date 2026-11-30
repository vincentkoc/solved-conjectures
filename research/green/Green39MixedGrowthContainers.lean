import Green39ShortDifferenceContainer

/-! # Size and description of reflected test-set containers under small mixed growth -/

open Finset Green39ShortDifferenceContainer
open scoped Classical Pointwise

namespace Green39MixedGrowthContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem add_zero_cost (T S : Finset G) : (T+insert 0 S).card ≤ T.card+(T+S).card := by
  have sub : T+insert 0 S ⊆ T∪(T+S) := by
    intro y hy
    obtain ⟨t,ht,s,hs,rfl⟩ := mem_add.mp hy
    rcases mem_insert.mp hs with rfl|hs
    · simpa using mem_union_left (T+S) ht
    · exact mem_union_right _ (mem_add.mpr ⟨t,ht,s,hs,rfl⟩)
  exact (card_le_card sub).trans (card_union_le ..)

theorem iterates (T S : Finset G) (ne : T.Nonempty) {K : ℕ}
    (growth : (T+S).card ≤ K*T.card) (h : ℕ) :
    (h • insert 0 S).card ≤ (K+1)^h*T.card ∧
    (envelope h (insert 0 S)).card ≤ (K+1)^(h+h)*T.card := by
  let E := insert (0:G) S
  have enlarged : (T+E).card ≤ (K+1)*T.card := by
    apply (add_zero_cost T S).trans
    rw [Nat.add_mul,one_mul]
    omega
  have ratio : ((T+E).card / (T.card:ℚ≥0)) ≤ (K+1:ℕ) := by
    apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr ne)).mpr
    exact_mod_cast enlarged
  constructor
  · have bound := pluennecke_ruzsa_inequality_nsmul_add ne E h
    apply (show (h • E).card≤_ from ?_)
    exact_mod_cast (bound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio h) (by positivity)))
  · have bound := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ne E h h
    change (h • E - h • E).card ≤ _
    exact_mod_cast (bound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio (h+h)) (by positivity)))

theorem encode (T S : Finset G) (ne : T.Nonempty) {K b h : ℕ} (pos : 0<b)
    (growth : (T+S).card≤K*T.card) (stop : (K+1)^h*T.card<b^h) :
    ∃ D : Finset G,D.card≤h*b+1 ∧ S⊆envelope h D ∧
      (envelope h D).card≤(K+1)^(h+h)*T.card := by
  obtain ⟨small,volume⟩ := iterates T S ne growth h
  obtain ⟨D,_,_,len,sub,cap⟩ := short_cover (insert 0 S) (mem_insert_self ..) pos h (small.trans_lt stop)
  exact ⟨D,len,(subset_insert ..).trans sub,cap.trans volume⟩

#print axioms add_zero_cost
#print axioms iterates
#print axioms encode

end Green39MixedGrowthContainers
