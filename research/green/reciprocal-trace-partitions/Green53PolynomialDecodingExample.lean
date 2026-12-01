import Green53ReciprocalCubePartitions

/-! # Equal binary cells with a codimension-zero witness in each self-sumset -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalColours
open scoped Classical Pointwise

namespace Green53TraceColours

theorem balanced (n : ℕ) (i : Fin 2) : (univ.filter (fun x => x∈cell n i)).card=2^(n+3) := by
  classical
  let _ : Fintype (E n) := Fintype.ofFinite _
  have row : rowSum (1:E n) 0=Fintype.card (E n) := by
    have char_square (x : E n) : additive x*additive x=1 := by
      rw [←additive_sum,CharTwo.add_self_eq_zero]
      simp [additive,sign_zero]
    simp [rowSum,char_square]
  have eq := representation_count (K := E n) (c := 1) one_ne_zero 0 (i:F)
  rw [row,coord_card] at eq
  have er : reps (1:E n) 0 i=(univ.filter (fun x => x∈cell n i)).card := by
    apply Finset.card_equiv (coordinates n).toEquiv
    intro x
    simp only [mem_filter,mem_univ,true_and,add_zero,and_self,colour,cell,Set.mem_setOf_eq,
      bit,one_mul,LinearEquiv.coe_toEquiv,LinearEquiv.symm_apply_apply]
  rw [er] at eq
  have pow : (2:ℕ)^(n+4)=2^(n+3)*2 := pow_succ ..
  rw [pow] at eq
  omega

theorem zero_codimension (n : ℕ) (i : Fin 2) :
    ∃ S : AffineSubspace F (Cube (n+4)),
      (S : Set (Cube (n+4)))⊆cell n i+cell n i ∧
      Module.finrank F S.direction=n+4 := by
  refine ⟨⊤,?_,?_⟩
  · rw [full_sumsets]
    exact Set.subset_univ _
  · rw [AffineSubspace.direction_top,finrank_top,Module.finrank_fin_fun]

end Green53TraceColours

#print axioms Green53TraceColours.balanced
#print axioms Green53TraceColours.zero_codimension
