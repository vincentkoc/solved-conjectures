import Green51PlaneRelabeling

/-! # Finite descent for all ternary plane profiles -/

namespace Green51AffineRows
open Finset
def representatives : Finset ℕ := {0,1,4,13,14,31,40,41,120,121,122,123,124,364,365,377,1093,1094,1097,1106}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem index_spec : ∀ o:Profile,index o < 2187 ∧ profile (index o)=o := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem descends : ∀ n:Fin 2187, n.val∈representatives ∨
    ∃ u:Move,index (rename u (profile n.val))<n.val := by decide +kernel

theorem base_rigid {n:ℕ} (hn:n∈representatives) : Rigid (profile n) := by
  simp only [representatives,mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact profile_0
  · exact profile_1
  · exact profile_4
  · exact profile_13
  · exact profile_14
  · exact profile_31
  · exact profile_40
  · exact profile_41
  · exact profile_120
  · exact profile_121
  · exact profile_122
  · exact profile_123
  · exact profile_124
  · exact profile_364
  · exact profile_365
  · exact profile_377
  · exact profile_1093
  · exact profile_1094
  · exact profile_1097
  · exact profile_1106

theorem rigidity (o:Profile) : Rigid o := by
  generalize eq : index o=n
  induction n using Nat.strong_induction_on generalizing o with
  | h n ih =>
    have spec := index_spec o
    rw [eq] at spec
    rcases descends ⟨n,spec.1⟩ with mem|⟨u,less⟩
    · exact spec.2 ▸ base_rigid mem
    · apply rigid_rename u o
      change index (rename u (profile n)) < n at less
      rw [spec.2] at less
      exact ih _ less _ rfl
end Green51AffineRows

#print axioms Green51AffineRows.representatives
#print axioms Green51AffineRows.index_spec
#print axioms Green51AffineRows.descends
#print axioms Green51AffineRows.base_rigid
#print axioms Green51AffineRows.rigidity
