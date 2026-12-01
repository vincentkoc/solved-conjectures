import Green51RandomShearCoverageLaw

/-! # one and two specified nonzero power values under uniform coefficient sampling -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem pair_rank {x y : K} (nx : x≠0) (ny : y≠0) (hne : x≠y) :
    Module.finrank F (Submodule.span F (({x,y}:Finset K):Set K))=2 := by
  classical
  let v : Fin 2 → K := ![x,y]
  have ind : LinearIndependent F v := by
    apply linearIndependent_fin2.mpr
    refine ⟨ny,?_⟩
    intro a
    have bits : a=0 ∨ a=1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases bits with rfl|rfl
    · simpa [v] using nx.symm
    · simpa [v] using hne.symm
  have eq : (({x,y}:Finset K):Set K)=Set.range v := by
    ext a
    simp only [Finset.mem_coe,mem_insert,mem_singleton,Set.mem_range]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [v]
  rw [eq,finrank_span_eq_card ind,Fintype.card_fin]

variable {I : Type*} [Fintype I]

theorem single_rate (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F)) {x : K} (nx : x≠0) :
    ((hit u V x).card:ℚ)/Fintype.card (I → K) = ((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹ := by
  have h := intersection_count u nu V ({x} : Finset K)
  have rank : Module.finrank F (Submodule.span F (({x}:Finset K):Set K))=1 := by
    rw [coe_singleton]; exact finrank_span_singleton nx
  have event : ({x}:Finset K).inf (hit u V)=hit u V x := by ext b;simp [intersection_mem]
  rw [rank,one_mul,zpow_neg,zpow_natCast,event] at h
  exact h

theorem double_rate (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F)) {x y : K}
    (nx : x≠0) (ny : y≠0) (hne : x≠y) :
    (((hit u V x)∩(hit u V y)).card:ℚ)/Fintype.card (I → K) =
      (((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹)^2 := by
  have h := intersection_count u nu V ({x,y} : Finset K)
  have event : ({x,y}:Finset K).inf (hit u V)=hit u V x∩hit u V y := by ext b;simp [intersection_mem]
  rw [event,pair_rank nx ny hne,zpow_neg,zpow_natCast,Nat.mul_comm 2 _,pow_mul,←inv_pow] at h
  exact h

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.pair_rank
#print axioms Green51RandomFrobeniusShears.single_rate
#print axioms Green51RandomFrobeniusShears.double_rate
