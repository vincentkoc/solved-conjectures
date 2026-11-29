import Green53WalshCoordinateCharge

/-! # First-order and second-order bounds for binary subset-sum fibres -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

theorem plus_ne {x y : V J} (diff : y≠x) : x+y≠0 := by
  intro eq
  apply diff
  calc
    y = x+(x+y) := by rw [←add_assoc,ZModModule.add_self,zero_add]
    _ = x := by rw [eq,add_zero]

theorem nonzero_mass (A : Finset (V J)) (D : ℕ) {w : ℝ} (hw : 0≤w)
    (small : 2*(D:ℝ)*w≤1) : (∀ j,(active A j).card≤D) →
    ∀ s : V J, s≠0 → mass A s w ≤ 2*w*mass A 0 w := by
  classical
  refine Finset.strongInductionOn A ?_
  intro A ih
  intro deg s ns
  obtain ⟨j,nj⟩ := nonzero_coordinate s ns
  let P := active A j
  let M := mass A 0 w
  have mp : 0≤M := mass_nonneg _ _ hw
  have term (r : V J) (hr : r∈P) :
      w*mass (A.erase r) (s+r) w ≤ w*(2*w*M) + (if r=s then w*M else 0) := by
    have sub : A.erase r⊆A := erase_subset _ _
    have minor : mass (A.erase r) 0 w≤M := zero_mono sub hw
    by_cases eq:r=s
    · rw [eq,ZModModule.add_self,if_pos rfl]
      exact (mul_le_mul_of_nonneg_left (eq ▸ minor) hw).trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg eq,add_zero]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (ih (A.erase r) (erase_ssubset (mem_filter.mp hr).1)
        (fun u => (card_le_card (active_mono sub u)).trans (deg u)) _ (plus_ne eq)).trans
      exact mul_le_mul_of_nonneg_left minor (by positivity)
  have single : (∑ r∈P,if r=s then w*M else 0) ≤ w*M := by
    classical
    simp only [sum_ite_eq',Finset.sum_const_zero]
    split_ifs <;> first | exact le_rfl | positivity
  calc
    _ ≤ ∑ r∈P,w*mass (A.erase r) (s+r) w := charge A s j nj hw
    _ ≤ ∑ r∈P,(w*(2*w*M) + (if r=s then w*M else 0)) := sum_le_sum term
    _ ≤ (D:ℝ)*(w*(2*w*M))+w*M := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast deg j) (by positivity)) single
    _ ≤ 2*w*M := by nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg hw mp)]

theorem missing_mass (A : Finset (V J)) (D : ℕ) {w : ℝ} (hw : 0≤w)
    (small : 2*(D:ℝ)*w≤1) (degree : ∀ j,(active A j).card≤D)
    (s : V J) (ns : s≠0) (absent : s∉A) :
    mass A s w ≤ 2*(D:ℝ)*w^2*mass A 0 w := by
  classical
  obtain ⟨j,nj⟩ := nonzero_coordinate s ns
  have mp := mass_nonneg A 0 hw
  calc
    _ ≤ ∑ r∈active A j,w*mass (A.erase r) (s+r) w := charge A s j nj hw
    _ ≤ ∑ _r∈active A j,w*(2*w*mass A 0 w) := by
      apply sum_le_sum
      intro r hr
      have sub : A.erase r⊆A := erase_subset _ _
      have diff : r≠s := fun eq => absent (eq ▸ (mem_filter.mp hr).1)
      apply mul_le_mul_of_nonneg_left _ hw
      apply (nonzero_mass (A.erase r) D hw small (fun u => (card_le_card (active_mono sub u)).trans (degree u)) _ (plus_ne diff)).trans
      exact mul_le_mul_of_nonneg_left (zero_mono sub hw) (by positivity)
    _ ≤ (D:ℝ)*(w*(2*w*mass A 0 w)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree j) (by positivity)
    _ = _ := by ring
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.plus_ne
#print axioms Green53WalshSyndromeCounts.nonzero_mass
#print axioms Green53WalshSyndromeCounts.missing_mass
