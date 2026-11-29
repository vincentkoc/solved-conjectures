import Green35SidonSparseLimit
import Green35PolynomialRatio

/-! The unconditional Green 35 upper bound for the finite ordered-cap problem. -/
namespace Green35Sidon
open Finset Polynomial Green35Polynomial

noncomputable def indicatorPoly (A : Finset ℕ) : ℝ[X] :=
  ∑ i ∈ A, X^i

theorem indicator_coeff (A : Finset ℕ) (j : ℕ) :
    (indicatorPoly A).coeff j = if j∈A then 1 else 0 := by
  simp [indicatorPoly,finsetSum_coeff,coeff_X_pow]

theorem indicator_square (A : Finset ℕ) (j : ℕ) :
    ((indicatorPoly A)^2).coeff j = (fiber A j).card := by
  simp only [indicatorPoly,pow_two,sum_mul,mul_sum,←pow_add,finsetSum_coeff,coeff_X_pow]
  rw [←sum_product']
  rw [fiber,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp_all <;> omega

theorem indicator_green_upper {A : Finset ℕ} {g n : ℕ} (fit : A ⊆ range n)
    (cap : ∀ z, (fiber A z).card ≤ g) :
    (A.card:ℝ)^2 ≤ B*g*n := by
  have B0 : 0≤B := inv_nonneg.mpr green_positive.le
  by_cases hA : A.Nonempty
  · let P := indicatorPoly A
    have val : P.eval 1 = A.card := by simp [P,indicatorPoly,eval_finsetSum]
    have pn : P≠0 := by
      intro eq
      rw [eq,eval_zero] at val
      exact (Nat.cast_ne_zero.mpr (card_ne_zero.mpr hA)) val.symm
    have ha : P.natDegree∈A := by
      by_contra miss
      exact (leadingCoeff_ne_zero.mpr pn) (by
        change (indicatorPoly A).coeff P.natDegree=0
        rw [indicator_coeff,if_neg miss])
    have deg := mem_range.mp (fit ha)
    have hn : 0<n := by omega
    have hcoeff (i : ℕ) : 0≤P.coeff i := by simp only [P,indicator_coeff];split_ifs <;> norm_num
    have posH := height_pos (pow_ne_zero 2 pn)
    have hcap : height (P^2) ≤ g := by
      apply sup'_le
      intro i _
      rw [show (P^2).coeff i=((fiber A i).card:ℝ) from indicator_square A i,abs_of_nonneg (by positivity)]
      exact_mod_cast cap i
    have b := ratio_le_B hn (show (P.eval 1)^2/((n:ℝ)*height (P^2)) ∈ ratios n from
      ⟨P,pn,deg,hcoeff,rfl⟩)
    rw [div_le_iff₀ (show 0<(n:ℝ)*height (P^2) by positivity),val] at b
    calc (A.card:ℝ)^2 ≤ B*((n:ℝ)*height (P^2)) := b
         _ ≤ B*((n:ℝ)*g) := by gcongr
         _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hA];simp;positivity

theorem extremal_green_upper (g n : ℕ) :
    (extremal g n:ℝ)^2 ≤ B*g*n := by
  obtain ⟨A,fit,cap,e⟩ := extremal_attained g n
  simpa only [e] using indicator_green_upper fit cap

#print axioms indicatorPoly
#print axioms indicator_coeff
#print axioms indicator_square
#print axioms indicator_green_upper
#print axioms extremal_green_upper
end Green35Sidon
