import Green53IndependentArrayTests

/-! # Exponential bounds for the largest cell of a uniform word histogram -/

open scoped Pointwise

open Finset Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

noncomputable def occupancy {n : ℕ} (y : Fin n→A) (a : A) := (univ.filter fun j => y j=a).card

theorem histogram_sum (a : A) (n : ℕ) :
    ∑ y : Fin n→A,(2:ℝ)^occupancy y a=((Fintype.card A:ℝ)+1)^n := by
  classical
  let f (j : Fin n) (x : A) : ℝ := if x=a then 2 else 1
  have each (y : Fin n→A) : (2:ℝ)^occupancy y a=∏ j,f j (y j) := by
    simp [occupancy,f,prod_ite,prod_const]
  have one (j : Fin n) : ∑ x : A,f j x=(Fintype.card A:ℝ)+1 := by
    have eqn (x : A) : f j x=1+(if x=a then 1 else 0) := by by_cases h : x=a <;> simp [f,h] <;> norm_num
    simp_rw [eqn]
    simp [sum_add_distrib]
  simp_rw [each]
  rw [←Fintype.prod_sum]
  simp [one]

theorem histogram_mass (n s : ℕ) :
    mass (fun y : Fin n→A => ∃ a,s≤occupancy y a) ≤
      (Fintype.card A:ℝ)*(1+1/Fintype.card A)^n/2^s := by
  classical
  let U (a : A) := univ.filter fun y : Fin n→A => s≤occupancy y a
  have single (a : A) : ((U a).card:ℝ)*2^s≤((Fintype.card A:ℝ)+1)^n := by
    calc
      _ = ∑ _y∈U a,(2:ℝ)^s := by simp
      _ ≤ ∑ y∈U a,(2:ℝ)^occupancy y a := sum_le_sum fun y hy =>
        pow_le_pow_right₀ (by norm_num) (mem_filter.mp hy).2
      _ ≤ ∑ y : Fin n→A,(2:ℝ)^occupancy y a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = _ := histogram_sum a n
  let Bad := univ.biUnion U
  have B : ∀ y,y∈Bad ↔ ∃ a,s≤occupancy y a := by simp [Bad,U]
  rw [mass_finset _ Bad B]
  have total := (Nat.cast_le (α:=ℝ)).mpr (card_biUnion_le (s:=(univ:Finset A)) (t:=U))
  rw [Nat.cast_sum] at total
  have weighted := mul_le_mul_of_nonneg_right total (show (0:ℝ)≤2^s by positivity)
  rw [sum_mul] at weighted
  have sum := weighted.trans (sum_le_sum (s:=(univ:Finset A)) fun a _ => single a)
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  have pos : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  have rat : (1:ℝ)+1/Fintype.card A=(Fintype.card A+1)/Fintype.card A := by field_simp
  rw [rat,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  dsimp [Bad]
  field_simp
  nlinarith only [sum]

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.occupancy
#print axioms Green53ThreeZeroHammingWindow.histogram_sum
#print axioms Green53ThreeZeroHammingWindow.histogram_mass
