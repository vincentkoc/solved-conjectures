import Green33ExactCyclicLiftSizes
import Green33StrictReduction

/-! Rescaling all attainable normalized sizes above a fixed quotient basis
with isolated doubles. -/
namespace Green33DiagonalLift
open Finset Filter
open scoped Pointwise Topology

def ordinaryCoefficient (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ+ in atTop, ∃ B : Finset (ZMod n),
    B+B=univ ∧ |(B.card : ℝ)/Real.sqrt n-c|<ε

def maskedCoefficient (M : ℕ+) (S : Finset (ZMod M)) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ+ in atTop, ∃ A : Finset (ZMod (M.val*n.val)),
    A+A=univ ∧ (∀ a∈A,reduction M n a∈S) ∧
      |(A.card : ℝ)/Real.sqrt ((M.val:ℝ)*n.val)-c|<ε

private theorem ratio_factor (M n : ℕ+) (k m : ℕ) (pos : 0 < m) :
    (k:ℝ)/Real.sqrt ((M.val:ℝ)*n.val) =
      ((m:ℝ)/Real.sqrt M)*((k:ℝ)/m/Real.sqrt n) := by
  rw [Real.sqrt_mul (by positivity)]
  have hm : (m:ℝ)≠0 := by exact_mod_cast pos.ne'
  field_simp

private theorem rounding_error (k m : ℕ) (pos : 0 < m) {d : ℝ} (hd : 0<d) :
    |((k/m:ℕ):ℝ)/d-(k:ℝ)/m/d|<1/d := by
  have hm : (0:ℝ) < m := by exact_mod_cast pos
  have lo : ((k/m:ℕ):ℝ)*m≤k := by exact_mod_cast Nat.div_mul_le_self k m
  have hi : (k:ℝ) < m*(((k/m:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ k pos
  rw [← sub_div,abs_div,abs_of_pos hd,div_lt_div_iff_of_pos_right hd,abs_lt]
  constructor
  · have := (div_lt_iff₀ hm).mpr (show (k:ℝ)<(((k/m:ℕ):ℝ)+1)*m by linarith)
    linarith
  · have := (le_div_iff₀ hm).mpr lo
    linarith

theorem coefficient_iff (M : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ)
    (diag : isolatedDoubles S) (c : ℝ) :
    ordinaryCoefficient c ↔ maskedCoefficient M S (((S.card:ℝ)/Real.sqrt M)*c) := by
  let s := (S.card:ℝ)/Real.sqrt M
  have pm := cover_positive cover
  have pM : 0<Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast M.property)
  have ps : 0<s := div_pos (by exact_mod_cast pm) pM
  constructor
  · intro h ε he
    apply (h (ε/s) (div_pos he ps)).mono
    rintro n ⟨B,full,small⟩
    obtain ⟨A,sum,support,size⟩ := exact_copy M n S cover B full
    refine ⟨A,sum,support,?_⟩
    rw [ratio_factor M n A.card S.card pm,size,Nat.cast_mul,mul_div_cancel_left₀ _ (by exact_mod_cast pm.ne')]
    change |s*((B.card:ℝ)/Real.sqrt n)-s*c|<ε
    rw [← mul_sub,abs_mul,abs_of_pos ps]
    exact (lt_div_iff₀' ps).mp small
  · intro h ε he
    have half : 0<ε/2 := by linarith
    have grows : Tendsto (fun n : ℕ+ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
    have shrinks : Tendsto (fun n : ℕ+ => 1/Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grows
    apply ((h (s*(ε/2)) (mul_pos ps half)).and_eventually (shrinks.eventually_lt_const half)).mono
    rintro n ⟨⟨A,full,support,small⟩,error⟩
    obtain ⟨_,B,good,size⟩ := (exact_size_iff M n S cover diag A.card).mp ⟨A,full,support,rfl⟩
    refine ⟨B,good,?_⟩
    rw [ratio_factor M n A.card S.card pm] at small
    change |s*((A.card:ℝ)/S.card/Real.sqrt n)-s*c|<s*(ε/2) at small
    rw [← mul_sub,abs_mul,abs_of_pos ps,mul_lt_mul_iff_right₀ ps] at small
    have diff := rounding_error A.card S.card pm (Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast n.property))
    rw [size]
    exact lt_of_le_of_lt (abs_sub_le _ ((A.card:ℝ)/S.card/Real.sqrt n) _)
      (by change 1/Real.sqrt n<ε/2 at error; linarith)

theorem green_iff_masked (M : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ)
    (diag : isolatedDoubles S) :
    Green33StrictReduction.OrdinaryLimit ↔
      maskedCoefficient M S (((S.card:ℝ)/Real.sqrt M)*Real.sqrt 2) :=
  coefficient_iff M S cover diag _

#print axioms coefficient_iff
#print axioms green_iff_masked
end Green33DiagonalLift
