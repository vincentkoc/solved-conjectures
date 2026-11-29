import Green53GrowingBasisIntersections
import Green53AntipodalRadiusBarrier

/-! # Distinct bases in the large collection and the obstruction from reusing one basis -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
open scoped Classical

theorem opposite_centres {n : ℕ} (x : Cube n) : hammingDist x 0+hammingDist x 1=n := by
  have eqn : hammingDist (x+1) 0=hammingDist x 1 := by
    unfold hammingDist
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ a : ZMod 2, a+1≠0 ↔ a≠1 from by decide) _
  simpa only [eqn] using antipodal_distances x 0

theorem dictionary_injective {n L K Q : ℕ} (b : Fin L → Frame n)
    (good : all_selections K (uniform_hole Q) b) (two : 2≤K) (enough : K≤L) : Function.Injective b := by
  classical
  intro i j same
  by_contra ne
  have size : ({i,j} : Finset (Fin L)).card≤K := by simpa [ne] using two
  obtain ⟨H,_,clear⟩ := selected_flats b good {i,j} size enough
  let c (l : Fin L) : Cube n := if l=j then (b j).symm 1 else 0
  obtain ⟨x,hx⟩ := clear c
  have a := hx 0 H.zero_mem i (by simp)
  have d := hx 0 H.zero_mem j (by simp)
  simp only [c,ne,if_false,map_zero,add_zero,same] at a
  simp only [c,if_true,LinearEquiv.apply_symm_apply,add_zero] at d
  have lo : n/2 < hammingDist (b j x) 0 := (Nat.le_add_right (n/2) (n/Q)).trans_lt a
  have hi : n/2 < hammingDist (b j x) 1 := (Nat.le_add_right (n/2) (n/Q)).trans_lt d
  have dist := opposite_centres (b j x)
  omega

theorem distinct_dictionary (K n : ℕ) (two : 2≤K) (large : dimension_threshold K≤n) :
    ∃ b : Fin (2^(n/4/K)) ↪ Frame n, ∀ S : Finset (Fin (2^(n/4/K))), S.card≤K →
      ∃ H : Submodule (ZMod 2) (Cube n), n≤2*((growing_scale K)^2)*Module.finrank (ZMod 2) H ∧
        ∀ c : Fin (2^(n/4/K)) → Cube n, ∃ x : Cube n, ∀ h∈H, ∀ j∈S,
          n/2+n/growing_scale K < hammingDist (b j (x+h)) (b j (c j)) := by
  obtain ⟨b,good⟩ := dictionary_exists K n large
  have enough := dictionary_size n K large
  refine ⟨⟨b,dictionary_injective b good two enough⟩,fun S hs => ?_⟩
  simpa only [sq,Function.Embedding.coeFn_mk] using selected_flats b good S hs enough

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.opposite_centres
#print axioms Green53GrowingBasisCovers.dictionary_injective
#print axioms Green53GrowingBasisCovers.distinct_dictionary
