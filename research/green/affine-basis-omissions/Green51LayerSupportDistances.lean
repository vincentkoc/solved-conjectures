import Green51HammingBallCosets

/-! # Distances and the last occupied Hamming layer -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51TopLayers Green50Sharp
open scoped Classical symmDiff
namespace Green51ShellCompletions

def supportEquiv (n : ℕ) : 𝔽₂ n ≃ Finset (Fin n) where
  toFun := supp
  invFun := fun S => off Sᶜ
  left_inv x := by simp [supp_eq_compl]
  right_inv S := by simp [supp_eq_compl]

theorem support_model {n : ℕ} (x y : 𝔽₂ n) :
    supp (x + y) = supp x ∆ supp y := by
  ext i
  have cases' : ∀ b : F,b = 0 ∨ b = 1 := by decide
  rcases cases' (x i) with hx | hx <;> rcases cases' (y i) with hy | hy <;>
    simp [supp,mem_symmDiff,Pi.add_apply,hx,hy,ZModModule.add_self]

theorem distance_count {J : Type*} [DecidableEq J] (S T : Finset J) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have eq : S ∆ T = (S ∪ T) \ (S ∩ T) := by ext x; simp [mem_symmDiff];tauto
  have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
  have a := card_sdiff_add_card_eq_card sub
  have b := card_union_add_card_inter S T
  rw [eq]
  omega

end Green51ShellCompletions

#print axioms Green51ShellCompletions.supportEquiv
#print axioms Green51ShellCompletions.support_model
#print axioms Green51ShellCompletions.distance_count
