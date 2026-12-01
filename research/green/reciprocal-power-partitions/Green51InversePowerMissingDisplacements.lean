import Green51ReciprocalDisplacementCounts

/-! # Uniform bounds on displacements omitted by any pair of colour classes -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators Pointwise

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem bias_quarter {j : ℕ} (pos : 0 < j) {c : K} (nonzero : c≠0)
    (size : 16*cost j 0 ≤ Fintype.card K-1) : 4*|bias j c| ≤ (Fintype.card K:ℤ) := by
  have bound := polynomial_budget pos 0 nonzero (fun _ : K => (0:F)) (by intro x; rfl)
  have q : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have sn : 16*cost j 0+1 ≤ Fintype.card K := by
    have := Fintype.card_pos (α := K)
    omega
  have large : 16*(cost j 0:ℝ)+1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast sn
  have ratio : (cost j 0:ℝ)/((Fintype.card K:ℝ)-1) ≤ 1/16 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  simp only [sign_zero,mul_one,bias,Nat.zero_add,Nat.pow_one] at bound
  change |(bias j c:ℝ)/(Fintype.card K:ℝ)|^2 ≤ _ at bound
  have lim := bound.trans ratio
  have le : |(bias j c:ℝ)/(Fintype.card K:ℝ)| ≤ 1/4 := by nlinarith
  rw [abs_div,abs_of_pos (by linarith : (0:ℝ)<Fintype.card K),div_le_iff₀ (by positivity)] at le
  have realBound : 4*|(bias j c:ℝ)| ≤ (Fintype.card K:ℝ) := by linarith
  exact_mod_cast realBound

theorem missing_square {q s r : ℤ} (small : 4*|s|≤q) (a b : F)
    (miss : q+(sign a+sign b)*s+sign a*sign b*r=0) : q^2 ≤ 4*r^2 := by
  have signed (x : F) : sign x=1 ∨ sign x= -1 := by decide +revert
  have bound : q ≤ 2*|r| := by
    rcases signed a with ha|ha <;> rcases signed b with hb|hb <;>
      simp only [ha,hb] at miss <;> rcases abs_cases s with hs|hs <;>
      rcases abs_cases r with hr|hr <;> omega
  have h := pow_le_pow_left₀ (show 0≤q by linarith [abs_nonneg s]) bound 2
  norm_num only [mul_pow,sq_abs,show (2:ℤ)^2=4 by decide] at h
  exact h

theorem energy_bound {j : ℕ} (pos : 0 < j) {c : K} (nonzero : c≠0) :
    (∑ h : K,(row j c h)^2) ≤ 2*(cost j 1:ℤ)*(Fintype.card K:ℤ)^2 := by
  let q : ℤ := Fintype.card K
  have two : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card (α := K))
  have raw := moment_budget pos 1 nonzero
  have cap : (q-1)*(∑ h : K,(row j c h)^2) ≤ (cost j 1:ℤ)*q^3 := by
    rw [row_squares]
    simp only [cost,Nat.cast_mul]
    change (q-1)*powerMoment j 2 c ≤ _
    convert raw using 1 <;> ring
  apply le_of_mul_le_mul_left (a := q-1) _ (by omega)
  calc _ ≤ _ := cap
       _ ≤ _ := by nlinarith only [mul_nonneg (show 0≤q-2 by omega) (mul_nonneg (Int.natCast_nonneg (cost j 1)) (sq_nonneg q))]

noncomputable def missing (j : ℕ) (c : K) : Finset K :=
  univ.filter (fun h => ∃ a b : F,h∉cell j c a+cell j c b)

theorem missing_bound {j : ℕ} (pos : 0 < j) {c : K} (nonzero : c≠0)
    (size : 16*cost j 0 ≤ Fintype.card K-1) :
    (missing j c).card ≤ 8*cost j 1 := by
  classical
  let q : ℤ := Fintype.card K
  have small := bias_quarter pos nonzero size
  have localBound : ∀ h∈missing j c,q^2 ≤ 4*(row j c h)^2 := by
    intro h hh
    obtain ⟨a,b,absent⟩ := (mem_filter.mp hh).2
    have none : pairs j c h a b=0 := Nat.eq_zero_of_not_pos (fun hp => absent ((pairs_iff j c h a b).mp hp))
    have eq := four_pairs j c h a b
    rw [none] at eq
    exact missing_square small a b (by simpa using eq.symm)
  have full := sum_le_sum_of_subset_of_nonneg (subset_univ (missing j c)) (fun h _ _ => sq_nonneg (row j c h))
  have hsum := sum_le_sum localBound
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at hsum
  have entire := hsum.trans (mul_le_mul_of_nonneg_left (full.trans (energy_bound pos nonzero)) (by decide : (0:ℤ)≤4))
  have qpos : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := K)
  have result : ((missing j c).card:ℤ) ≤ 8*(cost j 1:ℤ) := by
    apply le_of_mul_le_mul_right (a := q^2) _ (pow_pos qpos _)
    dsimp [q] at entire ⊢
    convert entire using 1 <;> ring
  exact_mod_cast result

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.bias_quarter
#print axioms Green51ReciprocalPowers.missing_square
#print axioms Green51ReciprocalPowers.energy_bound
#print axioms Green51ReciprocalPowers.missing_bound
