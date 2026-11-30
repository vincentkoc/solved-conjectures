import Green51TruncatedRepresentationMass

/-! # A finite lower bound for the truncated first moment of the unit Poisson law -/

open scoped Pointwise

open Finset Filter Topology Real Green51CrossSumProfiles Green51SlicePoissonHistogram
namespace Green51SharpMixedMenus
open scoped Classical Pointwise

theorem unit_successor (j : ℕ) : ((j+1:ℕ):ℝ)*poisson_mass 1 (j+1)=poisson_mass 1 j := by
  unfold poisson_mass
  rw [Nat.factorial_succ]
  push_cast
  field_simp <;> simp

theorem first_sum (J : ℕ) :
    (∑ j∈range (J+1),(j:ℝ)*poisson_mass 1 j)=∑ j∈range J,poisson_mass 1 j := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,unit_successor]

theorem first_cap (k : ℕ) : (∑ j∈range k,(j:ℝ)*poisson_mass 1 j)≤1 := by
  cases k with
  | zero => simp
  | succ k => rw [first_sum];exact poisson_cap (by norm_num) _

theorem first_tail {J : ℕ} (jp : 0<J) :
    1-1/(J:ℝ)≤∑ j∈range (J+1),(j:ℝ)*poisson_mass 1 j := by
  rw [first_sum]
  have pos : (0:ℝ)<J := by exact_mod_cast jp
  have part (k : ℕ) : (∑ j∈range k,poisson_mass 1 j)≤(∑ j∈range J,poisson_mass 1 j)+1/J := by
    have term (j : ℕ) : poisson_mass 1 j≤(if j<J then poisson_mass 1 j else 0)+(j:ℝ)*poisson_mass 1 j/J := by
      have p : 0≤poisson_mass 1 j := by unfold poisson_mass;positivity
      by_cases h : j<J
      · rw [if_pos h];exact le_add_of_nonneg_right (by positivity)
      · rw [if_neg h,zero_add,le_div_iff₀ pos]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (show (J:ℝ)≤j by exact_mod_cast le_of_not_gt h) p
    have sum := sum_le_sum (s:=range k) (fun j _ => term j)
    rw [sum_add_distrib,←sum_filter,←sum_div] at sum
    have low : ((range k).filter (fun j => j<J))⊆range J := fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact sum.trans (add_le_add (sum_le_sum_of_subset_of_nonneg low (fun j _ _ => by unfold poisson_mass;positivity))
      (div_le_div_of_nonneg_right (first_cap k) pos.le))
  have total := le_of_tendsto (poisson_partial 1) (Eventually.of_forall part)
  linarith

theorem comparison {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G] (B A : Finset G) (J : ℕ) :
    (∑ j∈range (J+1),(j:ℝ)*poisson_mass 1 j)≤truncated_mean B A J+
      2*(J+1:ℕ)*J*mixed_distance B A 1 := by
  have term (j : ℕ) (hj : j∈range (J+1)) : (j:ℝ)*(poisson_mass 1 j-fraction univ (translate_row A) B j)≤
      2*J*mixed_distance B A 1 := by
    have h := (abs_le.mp (atom_error univ (translate_row A) B (by norm_num : (0:ℝ)≤1) j)).1
    have v : poisson_mass 1 j-fraction univ (translate_row A) B j≤2*mixed_distance B A 1 := by
      change -(2*mixed_distance B A 1)≤_ at h;linarith
    have pos : 0≤2*mixed_distance B A 1 := by unfold mixed_distance histogram_distance;positivity
    have le : (j:ℝ)≤J := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    calc _ ≤ (j:ℝ)*(2*mixed_distance B A 1) := mul_le_mul_of_nonneg_left v (by positivity)
         _ ≤ (J:ℝ)*(2*mixed_distance B A 1) := mul_le_mul_of_nonneg_right le pos
         _ = _ := by ring
  have s := sum_le_sum term
  simp only [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at s
  unfold truncated_mean
  linarith only [s]

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.unit_successor
#print axioms Green51SharpMixedMenus.first_sum
#print axioms Green51SharpMixedMenus.first_cap
#print axioms Green51SharpMixedMenus.first_tail
#print axioms Green51SharpMixedMenus.comparison
