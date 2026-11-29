import Green51MissingDerivativeCounts
import Green51SurjectiveDerivatives

/-! # How many finite binary maps have every derivative surjective -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51FibreGraphs Finset
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def completeMaps (W V : Type*) [AddCommGroup W] [AddCommGroup V]
    [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] := univ.filter (Complete (W:=W) (G:=V))

theorem incomplete_budget : let m := Fintype.card W; let v := Fintype.card V
    v^m ≤ (completeMaps W V).card + v*(v-1)^m + (m*v)*(v*(v-1))^(m/2) := by
  dsimp only
  let R := (univ : Finset V).biUnion (missValue W)
  let D := (univ : Finset (W×V)).biUnion fun z => if z.1=0 then ∅ else missDerivative z.1 z.2
  have inc : (univ : Finset (W→V)) ⊆ (completeMaps W V ∪ R)∪D := by
    intro f _
    by_cases all : Complete f
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,all⟩))
    · by_cases surj : Function.Surjective f
      · have bad : ¬∀ u : W, u≠0 → ∀ a : V, ∃ x, f x+f (x+u)=a := fun h => all ⟨surj,h⟩
        push_neg at bad
        obtain ⟨u,hu,a,fail⟩ := bad
        apply mem_union_right _ (mem_biUnion.mpr ⟨(u,a),mem_univ _,?_⟩)
        simpa only [if_neg hu,missDerivative,mem_filter,mem_univ,true_and] using fail
      · unfold Function.Surjective at surj
        push_neg at surj
        obtain ⟨a,miss⟩ := surj
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,miss⟩⟩))
  have rb : R.card ≤ Fintype.card V*(Fintype.card V-1)^(Fintype.card W) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (fun (a : V) _ => absent_value_bound (W:=W) a)
  have db : D.card ≤ (Fintype.card W*Fintype.card V)*(Fintype.card V*(Fintype.card V-1))^(Fintype.card W/2) := by
    apply card_biUnion_le.trans
    have cell (z : W×V) : (if z.1=0 then ∅ else missDerivative z.1 z.2).card ≤
        (Fintype.card V*(Fintype.card V-1))^(Fintype.card W/2) := by
      by_cases h : z.1=0
      · simp [h]
      · simpa only [if_neg h] using derivative_bound z.1 h z.2
    simpa [Fintype.card_prod] using sum_le_sum (s:=univ) (fun z _ => cell z)
  have total := (card_le_card inc).trans (card_union_le ..)
  rw [card_univ,Fintype.card_fun] at total
  exact total.trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left rb _)) db)

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.completeMaps
#print axioms Green51ExceptionalRoots.incomplete_budget
