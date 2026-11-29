import Green53WalshSubsetMass

/-! # Removing a character detected by a nonzero target coordinate -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def active (A : Finset (V J)) (j : J) := A.filter fun r => r j≠0

theorem active_mono {A B : Finset (V J)} (ab : A⊆B) (j : J) : active A j ⊆ active B j :=
  filter_subset_filter _ ab

theorem hits (T : Finset (V J)) (s : V J) (eq : ∑ r∈T,r=s) (j : J) (nz : s j≠0) :
    ∃ r∈T, r j≠0 := by
  by_contra! allZero
  have h := congrFun eq j
  rw [Finset.sum_apply,sum_eq_zero allZero] at h
  exact nz h.symm

theorem charge (A : Finset (V J)) (s : V J) (j : J) (nz : s j≠0) {w : ℝ} (hw : 0≤w) :
    mass A s w ≤ ∑ r∈active A j,w*mass (A.erase r) (s+r) w := by
  classical
  calc
    _ ≤ ∑ T∈subsets A s,∑ r∈active A j,if r∈T then w^T.card else 0 := by
      apply sum_le_sum
      intro T ht
      obtain ⟨sub,eq⟩ := mem_filter.mp ht
      obtain ⟨r,hr,one⟩ := hits T s eq j nz
      have mem : r∈active A j := mem_filter.mpr ⟨(mem_powerset.mp sub) hr,one⟩
      have le := single_le_sum (f:=fun r : V J => if r∈T then w^T.card else 0)
        (s:=active A j) (fun u _ => by split_ifs <;> positivity) mem
      simpa only [if_pos hr] using le
    _ = ∑ r∈active A j,∑ T∈subsets A s,if r∈T then w^T.card else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      rw [←with_mass A s r (mem_filter.mp hr).1 w,sum_filter]

theorem nonzero_coordinate (s : V J) (hn : s≠0) :
    ∃ j, s j≠0 := by
  by_contra! absent
  exact hn (funext absent)
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.active
#print axioms Green53WalshSyndromeCounts.active_mono
#print axioms Green53WalshSyndromeCounts.hits
#print axioms Green53WalshSyndromeCounts.charge
#print axioms Green53WalshSyndromeCounts.nonzero_coordinate
