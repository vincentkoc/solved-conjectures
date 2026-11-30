import Green26TernaryDifferenceWeights

/-! # The exact third-field moment of a two-coordinate shear -/

open Finset Green26TernaryDifferenceWeights
open scoped Classical

namespace Green26TernaryTwoSiteMoment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem split_weight (i : ι) (x : ι → F) :
    weight x = digit (x i) * weight (fun t : {r : ι // r ≠ i} => x t) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  apply prod_subtype
  simp

theorem size_tail (i : ι) : Fintype.card {r : ι // r ≠ i} = Fintype.card ι - 1 := by
  simp [Fintype.card_subtype_compl]

def factor (v : F) : ℕ := if v = 0 then 6 else 5

theorem one_digit {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (v : F) :
    ∑ u : F, digit u * digit (a*u+b*v) = factor v := by
  have h (c d t : F) : (∑ u : F, digit u * digit (c*u+d*t)) =
      if c = 0 then 4 * digit (d*t) else if d = 0 then 6 else factor t := by
    fin_cases c <;> fin_cases d <;> fin_cases t <;> decide
  simpa [ha,hb] using h a b v

theorem single_site (j : ι) :
    (∑ x : ι → F, factor (x j) * (weight x)^2) = 34 * 6^(Fintype.card ι-1) := by
  classical
  let E := Equiv.funSplitAt j F
  let f (p : F × ({r : ι // r ≠ j} → F)) :=
    (factor p.1 * (digit p.1)^2) * (weight p.2)^2
  have he (x : ι → F) : factor (x j) * (weight x)^2 = f (E x) := by
    rw [split_weight j x]
    change _ = (factor (x j) * (digit (x j))^2) * (weight (fun t : {r : ι // r ≠ j} => x t))^2
    ring
  simp_rw [he]
  rw [E.sum_comp f,Fintype.sum_prod_type_right]
  simp only [f,← sum_mul,show (∑ u : F, factor u * (digit u)^2) = 34 by decide,
    ← mul_sum]
  congr 1
  have h := square_total (ι := {r : ι // r ≠ j})
  rw [size_tail] at h
  convert! h

theorem two_site (i j : ι) (hij : i ≠ j) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ x : ι → F, digit (x i) * digit (a*x i+b*x j) *
      (weight (fun t : {r : ι // r ≠ i} => x t))^2) = 34 * 6^(Fintype.card ι-2) := by
  classical
  let E := Equiv.funSplitAt i F
  let t : {r : ι // r ≠ i} := ⟨j,hij.symm⟩
  let f (p : F × ({r : ι // r ≠ i} → F)) :=
    digit p.1 * digit (a*p.1+b*p.2 t) * (weight p.2)^2
  change (∑ x : ι → F, f (E x)) = _
  rw [E.sum_comp f,Fintype.sum_prod_type_right]
  simp only [f,← sum_mul,one_digit ha hb]
  rw [single_site t,size_tail]
  rfl

end Green26TernaryTwoSiteMoment

#print axioms Green26TernaryTwoSiteMoment.split_weight
#print axioms Green26TernaryTwoSiteMoment.size_tail
#print axioms Green26TernaryTwoSiteMoment.one_digit
#print axioms Green26TernaryTwoSiteMoment.single_site
#print axioms Green26TernaryTwoSiteMoment.two_site
