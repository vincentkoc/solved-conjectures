import Green51ProductLikelihoodFactors

/-! # Integral multiplicities for rational mean-one profiles -/

open scoped Pointwise

open Finset Real
namespace Green51OccupancyTypes
open scoped Classical
variable {d : ℕ} (w : Fin (d+1) → ℕ)

def total_mass := ∑ j:Fin (d+1),w j

theorem finite_law (pos : 0<total_mass w) :
    (∀ j,0≤proportions w (total_mass w) j) ∧
    (∀ j∉range (d+1),proportions w (total_mass w) j=0) ∧
    (∑ j∈range (d+1),proportions w (total_mass w) j)=1 := by
  refine ⟨fun _ => by unfold proportions;positivity,?_,?_⟩
  · intro j miss
    simp [proportions,extended_counts,show ¬j<d+1 by simpa using miss]
  · rw [←Fin.sum_univ_eq_sum_range]
    simp only [proportion_apply,←sum_div,←Nat.cast_sum]
    apply div_self
    exact_mod_cast pos.ne'

theorem extension_moment {a : ℕ} (fit : d≤a) (f : ℕ → ℕ) :
    (∑ j:Fin (a+1),extended_counts w j*f j)=∑ i:Fin (d+1),w i*f i := by
  let g := fun j : ℕ => extended_counts w j*f j
  change (∑ j:Fin (a+1),g j)=_
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j∈range (d+1),g j := by
      symm;apply sum_subset (range_mono (by omega))
      intro j _ miss
      simp only [g,extended_counts,dif_neg (show ¬j<d+1 from fun h => miss (mem_range.mpr h)),zero_mul]
    _ = _ := by
      rw [←Fin.sum_univ_eq_sum_range];apply sum_congr rfl;intro j hj;simp only [g,extended_counts,dif_pos j.isLt]

theorem repeated_type {a b : ℕ} (fit : d≤a) (bp : 0<b) (wp : 0<total_mass w)
    (mean : (∑ j,w j*j.val)=total_mass w) (divides : total_mass w ∣ b) :
    ∃ m : Fin (a+1) → ℕ,(∑ j,m j)=b ∧ (∑ j,m j*j.val)=b ∧ proportions m b=proportions w (total_mass w) := by
  obtain ⟨t,rfl⟩ := divides
  have tp : 0<t := Nat.pos_of_mul_pos_left bp
  let m := fun j : Fin (a+1) => t*extended_counts w j
  have total := extension_moment w fit (fun _ => 1)
  simp only [mul_one] at total
  refine ⟨m,?_,?_,?_⟩
  · dsimp only [m];rw [←mul_sum,total,Nat.mul_comm];rfl
  · dsimp only [m];simp_rw [Nat.mul_assoc];rw [←mul_sum,extension_moment w fit (fun j => j),mean,Nat.mul_comm]
  · funext j
    by_cases hj : j<a+1
    · unfold proportions
      change ((if h : j<a+1 then m ⟨j,h⟩ else 0):ℕ)/((total_mass w*t:ℕ):ℝ)=_
      simp only [dif_pos hj,m,Nat.cast_mul]
      field_simp
    · have small : ¬j<d+1 := by omega
      simp [proportions,extended_counts,hj,small]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.total_mass
#print axioms Green51OccupancyTypes.finite_law
#print axioms Green51OccupancyTypes.extension_moment
#print axioms Green51OccupancyTypes.repeated_type
