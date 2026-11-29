import Green33AbelianDefectDensity

/-! Pass from exact sizes to size budgets for all ordinary abelian two-bases. -/
namespace Green33AbelianDefect
open Finset Filter
open scoped Topology Classical

def budgetOccurs (H k:ℕ):Prop:=
  ∃ a≤k,∃ q,witness H a q ∧ k^2≤2*q+H

noncomputable def budgetCount (H K:ℕ):ℕ:=((range K).filter (budgetOccurs H)).card

/-- Above the finite initial range a witness meeting the deficit threshold
for a budget must use every available label. -/
theorem budget_iff {H k:ℕ} (high:H+2<k) : budgetOccurs H k ↔ occurs H k := by
  constructor
  · rintro ⟨a,le,q,w,lim⟩
    obtain ⟨G,g,f,d,A,full,ha,order,_⟩:=w
    have ord:=Green33ReflectionRigidity.order_bound A full
    rw [ha,order] at ord
    have eq:a=k := by
      by_contra ne
      have small:a+1≤k := lt_of_le_of_ne le ne
      have diff:(a+1)*k≤k*k:=Nat.mul_le_mul_right _ small
      have ak:a*a≤a*k:=Nat.mul_le_mul_left _ le
      nlinarith only [diff,ak,ord,lim,high]
    subst k
    exact ⟨q,G,g,f,d,A,full,ha,order,lim⟩
  · rintro ⟨q,w⟩
    refine ⟨k,le_rfl,q,w,?_⟩
    obtain ⟨G,g,f,d,A,full,ha,order,lim⟩:=w
    exact lim

theorem budget_density_zero (H:ℕ):
    Tendsto (fun K:ℕ=>(budgetCount H K:ℝ)/K) atTop (𝓝 0) := by
  have small:Tendsto (fun K:ℕ=>((H+3:ℕ):ℝ)/K) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have cap:= (density_zero H).add small
  rw [zero_add] at cap
  apply squeeze_zero' (Eventually.of_forall fun K=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ cap
  apply Eventually.of_forall
  intro K
  have sub:(range K).filter (budgetOccurs H)⊆(range K).filter (occurs H)∪range (H+3) := by
    intro k hk
    obtain ⟨idx,ex⟩:=mem_filter.mp hk
    by_cases high:H+2<k
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,(budget_iff high).mp ex⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have raw:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at raw
  have lifted:(budgetCount H K:ℝ)≤(count H K:ℝ)+((H+3:ℕ):ℝ) := by exact_mod_cast raw
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right lifted (Nat.cast_nonneg (α:=ℝ) K)

#print axioms budget_iff
#print axioms budget_density_zero
end Green33AbelianDefect
