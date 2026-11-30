import Green39BernoulliSliceComparison

/-! # Monotone events on uniform slices and the independent-sampling mixture -/

open Finset Green39SliceExtensions Green39IndependentSliceProbability Green39WeightedSubsetAverage
open Green39IndependentHitting Green39ModalSliceMass
open scoped Classical

namespace Green39MonotoneSlices

variable {G : Type*} [Fintype G]

theorem increasing_step {P : Finset G → Prop} (up : Monotone P) {j : ℕ} (fit : j<Fintype.card G) :
    chance P j ≤ chance P (j+1) := by
  classical
  let N := Fintype.card G
  have pairs := count_step P j (N-j) (by
    intro S hs
    have eq : extend P S=univ \ S := by
      ext a
      simp only [mem_extend,mem_sdiff,mem_univ,true_and]
      exact and_iff_left (up (subset_insert _ _) (mem_good.mp hs).2)
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,(mem_good.mp hs).1])
  have jp : 0<N.choose j := Nat.choose_pos fit.le
  have sp : 0<N.choose (j+1) := Nat.choose_pos fit
  change (good P j).card/(N.choose j:ℝ) ≤ (good P (j+1)).card/(N.choose (j+1):ℝ)
  apply (div_le_div_iff₀ (by exact_mod_cast jp) (by exact_mod_cast sp)).mpr
  apply le_of_mul_le_mul_right _ (show 0<(j:ℝ)+1 by positivity)
  have eq := Nat.choose_succ_right_eq N j
  have count : ((N.choose (j+1):ℝ)*(j+1))=(N.choose j:ℝ)*(N-j:ℕ) := by exact_mod_cast eq
  have p : ((good P j).card:ℝ)*(N-j:ℕ) ≤ (good P (j+1)).card*(j+1) := by exact_mod_cast pairs
  nlinarith only [congrArg (fun t : ℝ => (good P j).card*t) count,mul_le_mul_of_nonneg_right p (show 0≤(N.choose j:ℝ) by positivity)]

theorem increasing {P : Finset G → Prop} (up : Monotone P) {i j : ℕ} (le : i≤j) (fit : j≤Fintype.card G) :
    chance P i ≤ chance P j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (increasing_step up fit)

theorem mixture (P : Finset G → Prop) (p q : ℝ) :
    avg p q univ (fun A : Finset G => mark (P A)) =
      ∑ j∈range (Fintype.card G+1), mass (Fintype.card G) p q j*chance P j := by
  classical
  let N := Fintype.card G
  rw [avg,sum_powerset]
  simp only [card_univ]
  apply sum_congr rfl
  intro j hj
  have fit : j≤N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have nz : (N.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos fit).ne'
  let w := p^j*q^(N-j)
  have cell : (∑ A∈(univ : Finset G).powersetCard j, p^A.card*q^(N-A.card)*mark (P A)) =
      ∑ A∈(univ : Finset G).powersetCard j, if P A then w else 0 := by
    apply sum_congr rfl
    intro A ha
    have eq := (mem_powersetCard.mp ha).2
    by_cases yes : P A <;> simp [mark,eq,w,yes]
  change _ = mass N p q j*chance P j
  rw [cell,←sum_filter]
  change (∑ _A∈good P j, w) = (N.choose j:ℝ)*w*((good P j).card/(N.choose j:ℝ))
  simp only [sum_const,nsmul_eq_mul]
  field_simp

#print axioms increasing
#print axioms mixture

end Green39MonotoneSlices
