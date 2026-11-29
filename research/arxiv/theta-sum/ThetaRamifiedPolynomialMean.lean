import ThetaRamifiedCharacterMean
import ThetaPrimeTensorEnergy
import ThetaShortPrimitiveKernel

/-! Finite Dirichlet polynomials have the unit-restricted integer diagonal uniformly along odd conductors. -/
namespace Arxiv.«2501.03234».ThetaRamifiedPolynomialMean
open Finset Filter Real DirichletCharacter ThetaRamifiedCharacterMean ThetaCharacterPolynomialEnergy
open ThetaPrimitiveMomentLower ThetaPrimitiveMomentScale
open scoped ComplexConjugate
noncomputable section

theorem diagonal {q : ℕ} [NeZero q] (a : ℕ) :
    (corr (good q) a a).re=if a.Coprime q then ((good q).card:ℝ) else 0 := by
  by_cases h : a.Coprime q
  · rw [if_pos h,corr,Complex.re_sum]
    have eq (χ : Char q) : (χ (a:ZMod q)*conj (χ (a:ZMod q))).re=1 := by
      have u : ‖χ (a:ZMod q)‖=1 := χ.unit_norm_eq_one (ZMod.unitOfCoprime a h)
      simp only [Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_re,u,one_pow]
    simp [eq]
  · simp [corr,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime a q).mp h),h]

theorem divisor_error (C : ℝ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop,Odd q → q.divisors.card*C ≤ ε*(good q).card := by
  filter_upwards [parameters,ThetaPrimeSquareMeanLimit.scale_top.eventually_ge_atTop C,
    ThetaRamifiedMomentBudget.relative he] with q P hC hr
  intro ho
  have h := P.2.1
  have x : 1≤ scale q := by linarith only [P.1]
  calc _ ≤ q.divisors.card*scale q := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
       _ ≤ (scale q)^2*scale q := mul_le_mul_of_nonneg_right h (zero_le_one.trans x)
       _ = scale q^3 := by ring
       _ ≤ scale q^120 := pow_le_pow_right₀ x (by decide)
       _ ≤ _ := hr ho

variable {ι : Type*} [Fintype ι]
def ideal (q : ℕ) (v : ι → ℕ) (w : ι → ℝ) : ℝ := ∑ i,if (v i).Coprime q then w i^2 else 0
def eval {q : ℕ} (v : ι → ℕ) (w : ι → ℝ) (χ : Char q) := ∑ i,(w i:ℂ)*χ (v i:ZMod q)
def budget (v : ι → ℕ) (w : ι → ℝ) := ∑ i,∑ j,|w i*w j| *((v i:ℝ)+v j)

theorem finite {q : ℕ} [NeZero q] (v : ι → ℕ) (w : ι → ℝ)
    (hi : Function.Injective v) (hp : ∀ i,0<v i) :
    |(∑ χ∈good q,‖eval v w χ‖^2)-(good q).card*ideal q v w| ≤ q.divisors.card*budget v w := by
  classical
  let c := fun i => if (v i).Coprime q then w i^2 else 0
  let d (i j : ι) := if i=j then ((good q).card:ℝ)*c i else 0
  have sumd (i) : ∑ j,d i j=(good q).card*(if (v i).Coprime q then w i^2 else 0) := by
    change (∑ j,if i=j then _ else _)=(good q).card*c i
    simp
  have pt (i j) : |w i*w j*(corr (good q) (v i) (v j)).re-d i j| ≤
      (q.divisors.card:ℝ)*(|w i*w j| *((v i:ℝ)+v j)) := by
    by_cases h : i=j
    · subst j
      have eq : w i*w i*(corr (good q) (v i) (v i)).re=d i i := by
        unfold d c
        rw [if_pos rfl,diagonal]
        split_ifs <;> ring
      rw [eq,sub_self,abs_zero]
      positivity
    · have hh := ThetaShortPrimitiveKernel.off_diagonal (q:=q) (hi.ne h) (hp j)
      have r := (Complex.abs_re_le_norm (corr (good q) (v i) (v j))).trans hh
      simp only [d,if_neg h,sub_zero,abs_mul (w i*w j)]
      exact (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans_eq (by ring)
  rw [show (∑ χ∈good q,‖eval v w χ‖^2)=_ from identity (good q) univ v w,ideal,mul_sum]
  simp_rw [←sumd]
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [budget,mul_sum]
  apply sum_le_sum;intro i _
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  exact sum_le_sum (fun j _ => pt i j)

theorem original (v : ι → ℕ) (w : ι → ℝ) (hi : Function.Injective v) (hp : ∀ i,0<v i)
    {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    |avg (q:=q) (eval v w)^2-ideal q v w|≤ε := by
  filter_upwards [divisor_error (budget v w) he,population_pos] with q H hG
  intro inst ho
  have hg := Nat.cast_pos (α:=ℝ).mpr (hG ho)
  have e := (finite (q:=q) v w hi hp).trans (H ho)
  rw [square,←div_eq_inv_mul,div_sub' hg.ne',abs_div,abs_of_pos hg,div_le_iff₀ hg]
  exact e

#print axioms diagonal
#print axioms finite
#print axioms original
end
end Arxiv.«2501.03234».ThetaRamifiedPolynomialMean
