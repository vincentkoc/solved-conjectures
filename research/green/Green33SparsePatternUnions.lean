import Green33PolynomialDivisorCriterion

/-! Upper Banach density zero for finite unions of root-index predicates. -/
namespace Green33PolynomialRigidity
open Finset Filter Green33PolynomialBudgets
open scoped Classical Topology

abbrev Sparse (E:ℕ→Prop):Prop:=zeroDensity (fun _=>E) 0

theorem sparse_of_late_blocks (E:ℕ→Prop) (r:ℕ) (law:∀ L:ℕ,∀ᶠ b:ℕ in atTop,
    ((range L).filter (fun i=>E (b+i))).card≤r) : Sparse E := by
  intro b
  apply vanishing_from_blocks (fun _=>E) 1 (by decide) _ (fun _=>0) b (by simp)
  refine ⟨r,fun L=>?_⟩
  obtain ⟨N,good⟩:=eventually_atTop.mp (law L)
  refine ⟨N+1,by omega,fun h s high=>?_⟩
  have low:N+1≤(N+1)*(h+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact good s (by simp only [pow_one] at high;omega)

theorem Sparse.eventually_mono {E F:ℕ→Prop} (rare:Sparse E)
    (imp:∀ᶠ n:ℕ in atTop,F n → E n) : Sparse F := by
  obtain ⟨N,law⟩:=eventually_atTop.mp imp
  intro b
  have small:Tendsto (fun V:ℕ=>(N:ℝ)/(V:ℝ)) atTop (𝓝 0):=tendsto_natCast_atTop_atTop.const_div_atTop _
  have lim:=(rare b).add small
  rw [zero_add] at lim
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim
  intro V
  have sub:(range V).filter (fun i=>F (b V+i)) ⊆ (range V).filter (fun i=>E (b V+i)) ∪ range N:=by
    intro i hi;obtain ⟨idx,hit⟩:=mem_filter.mp hi
    by_cases late:N≤b V+i
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,law _ late hit⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have cap:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at cap
  have raw:(hitCount (fun _=>F) 0 (b V) V:ℝ)≤(hitCount (fun _=>E) 0 (b V) V:ℝ)+N:=by exact_mod_cast cap
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right raw (Nat.cast_nonneg (α:=ℝ) V)

theorem sparse_of_eventually_not (E:ℕ→Prop) (late:∀ᶠ n:ℕ in atTop,¬E n) : Sparse E := by
  have empty:Sparse (fun _=>False):=by
    apply sparse_of_late_blocks _ 0
    intro L;exact .of_forall (fun _=>by simp)
  exact empty.eventually_mono late

theorem sparse_union {ι:Type*} (S:Finset ι) (E:ι→ℕ→Prop) (each:∀ i∈S,Sparse (E i)) :
    Sparse (fun n=>∃ i∈S,E i n) := by
  intro b
  have lim:Tendsto (fun V:ℕ=>∑ i∈S,(hitCount (fun _=>E i) 0 (b V) V:ℝ)/(V:ℝ)) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum S (fun i hi=>each i hi b)
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim
  intro V
  rw [←sum_div];apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let B (i:ι):=(range V).filter (fun t=>E i (b V+t))
  have sub:(range V).filter (fun t=>∃ i∈S,E i (b V+t))⊆S.biUnion B:=by
    intro t ht
    obtain ⟨idx,i,si,hit⟩:=mem_filter.mp ht
    exact mem_biUnion.mpr ⟨i,si,mem_filter.mpr ⟨idx,hit⟩⟩
  have left:hitCount (fun _ n=>∃ i∈S,E i n) 0 (b V) V=((range V).filter (fun t=>∃ i∈S,E i (b V+t))).card:=by
    unfold hitCount;congr 1;ext t;simp only [mem_filter]
  have right (i:ι):hitCount (fun _=>E i) 0 (b V) V=(B i).card:=by
    rfl
  rw [left];simp_rw [right]
  exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)

#print axioms sparse_of_late_blocks
#print axioms Sparse.eventually_mono
#print axioms sparse_union
end Green33PolynomialRigidity
