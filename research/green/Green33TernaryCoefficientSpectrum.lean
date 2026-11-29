import Green33DiagonalCoefficientTransfer
import Green33TernaryLiftMinimum

/-! Fixed ternary depth rescales the whole coefficient spectrum.
Unbounded depth forces the normalized size to diverge at every cofactor. -/
namespace Green33DiagonalLift
open Finset Filter
open scoped Pointwise

private lemma sqrt_three_pow (r : ℕ) : Real.sqrt ((3:ℝ)^r) = (Real.sqrt 3)^r := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]

theorem ternary_coefficient_iff (r : ℕ) (c : ℝ) :
    ordinaryCoefficient c ↔ maskedCoefficient (ternaryOrder r) (ternaryMask r)
      ((2/Real.sqrt 3)^r*c) := by
  have scale : ((ternaryMask r).card:ℝ)/Real.sqrt (ternaryOrder r)=(2/Real.sqrt 3)^r := by
    rw [mask_card]
    change ((2^r:ℕ):ℝ)/Real.sqrt ((3^r:ℕ):ℝ)=_
    push_cast
    rw [sqrt_three_pow,div_pow]
  simpa only [scale] using coefficient_iff _ _ (mask_full r) (mask_isolated r) c

theorem ternary_floor (r : ℕ) (n : ℕ+) (A : Finset (ZMod ((ternaryOrder r).val*n.val)))
    (full : A+A=univ) (support : ∀ a∈A,(reduction (ternaryOrder r) n a).val∈digits r) :
    (2/Real.sqrt 3)^r ≤ (A.card:ℝ)/Real.sqrt ((3:ℝ)^r*n.val) := by
  obtain ⟨B,good,small⟩ := (ternary_budget r n A.card).mp ⟨A,full,support,le_rfl⟩
  have count : n.val≤B.card*B.card := by
    simpa only [good,card_univ,ZMod.card] using (card_add_le : (B+B).card≤B.card*B.card)
  have realCount : (n.val:ℝ)≤(B.card:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using count : n.val≤B.card^2)
  have base : Real.sqrt n.val≤B.card := (Real.sqrt_le_iff).mpr ⟨by positivity,realCount⟩
  have capacity : (2:ℝ)^r*(B.card:ℝ)≤A.card := by exact_mod_cast small
  have three : 0<Real.sqrt 3 := by positivity
  rw [Real.sqrt_mul (by positivity),sqrt_three_pow,div_pow,le_div_iff₀ (by positivity)]
  calc
    ((2:ℝ)^r/(Real.sqrt 3)^r)*((Real.sqrt 3)^r*Real.sqrt n.val) = (2:ℝ)^r*Real.sqrt n.val := by
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left base (by positivity)).trans capacity

theorem increasing_depth {ι : Type*} {l : Filter ι} (r : ι→ℕ) (n : ι→ℕ+)
    (A : ∀ i,Finset (ZMod ((ternaryOrder (r i)).val*(n i).val))) (grows : Tendsto r l atTop)
    (full : ∀ i,A i+A i=univ) (support : ∀ i,∀ a∈A i,(reduction (ternaryOrder (r i)) (n i) a).val∈digits (r i)) :
    Tendsto (fun i=>((A i).card:ℝ)/Real.sqrt ((3:ℝ)^(r i)*(n i).val)) l atTop := by
  have h : 1<2/Real.sqrt 3 := (lt_div_iff₀ (by positivity)).mpr (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)])
  exact tendsto_atTop_mono (fun i=>ternary_floor (r i) (n i) (A i) (full i) (support i))
    ((tendsto_pow_atTop_atTop_of_one_lt h).comp grows)

#print axioms ternary_coefficient_iff
#print axioms ternary_floor
#print axioms increasing_depth
end Green33DiagonalLift
