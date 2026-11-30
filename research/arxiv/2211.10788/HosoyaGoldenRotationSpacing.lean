import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Bad approximation of the golden rotation, including rational shifts and rescaling. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real

private theorem irrational_factor {x : ℝ} (irr : Irrational x) {u v : ℤ} (hu : u≠0) :
    x*u-v≠0 := by
  intro h
  apply (irrational_iff_ne_rational x).mp irr v u hu
  exact (eq_div_iff (by exact_mod_cast hu)).mpr (by linarith)

theorem quadratic_spacing {u v : ℤ} (hu : u≠0) :
    1 ≤ |goldenRatio*u-v| * |goldenConj*u-v| := by
  let w := v^2-u*v-u^2
  have eq : (goldenRatio*u-v)*(goldenConj*u-v)=(w:ℝ) := by
    dsimp [w]
    push_cast
    linear_combination ((u:ℝ)^2)*goldenRatio_mul_goldenConj - ((u:ℝ)*v)*goldenRatio_add_goldenConj
  have nz : w≠0 := by
    intro h
    rw [h,Int.cast_zero] at eq
    exact (mul_ne_zero (irrational_factor goldenRatio_irrational hu)
      (irrational_factor goldenConj_irrational hu)) eq
  have one : (1:ℤ)≤|w| := by grind
  rw [←abs_mul,eq,←Int.cast_abs]
  exact_mod_cast one

noncomputable def angle (k : ℕ) (b : ℤ) (M : ℕ) : ℝ := (goldenRatio*k+b)/M

theorem scaled_spacing {k M h : ℕ} (hk : 0<k) (hM : 0<M) (hh : 0<h) (b : ℤ) :
    1≤ |angle k b M*h-round (angle k b M*h)| * ((M:ℝ)*(3*k+M)) * h := by
  let t := angle k b M*h
  let r := round t
  let u : ℤ := (k:ℤ)*h
  let v : ℤ := (M:ℤ)*r-b*h
  have mu : 0<(M:ℝ) := by exact_mod_cast hM
  have unz : u≠0 := by dsimp [u];positivity
  have ur : (0:ℝ)≤(u:ℝ) := by dsimp [u];push_cast;positivity
  have eq : goldenRatio*(u:ℝ)-v=(M:ℝ)*(t-r) := by
    dsimp [t,angle,u,v]
    push_cast
    field_simp; ring
  have near := abs_sub_round t
  have conjugate : |goldenConj*u-v| ≤ (3*(k:ℝ)+M)*h := by
    have diff : goldenConj*(u:ℝ)-v=(goldenRatio*(u:ℝ)-v)+(goldenConj-goldenRatio)*u := by ring
    rw [diff]
    apply (abs_add_le ..).trans
    rw [eq,abs_mul,abs_of_pos mu,abs_mul,abs_of_nonneg ur]
    have c : |goldenConj-goldenRatio|≤3 := abs_le.mpr ⟨by linarith [goldenRatio_lt_two,neg_one_lt_goldenConj],
      by linarith [goldenConj_neg,goldenRatio_pos]⟩
    have z := mul_le_mul_of_nonneg_right c ur
    have er := mul_le_mul_of_nonneg_left near mu.le
    change (M:ℝ)*|t-(r:ℝ)|≤_ at er
    have hr : (1:ℝ)≤h := by exact_mod_cast hh
    have hz : (0:ℝ)≤(M:ℝ)*((h:ℝ)-1) := mul_nonneg mu.le (by linarith)
    dsimp [u] at z ⊢
    push_cast at z ⊢
    nlinarith only [z,er,hz,mu]
  have cmp := (quadratic_spacing (v:=v) unz).trans (mul_le_mul_of_nonneg_left conjugate (abs_nonneg _))
  rw [eq,abs_mul,abs_of_pos mu] at cmp
  change 1≤ |t-(r:ℝ)| * ((M:ℝ)*(3*k+M)) * h
  nlinarith only [cmp]

#print axioms quadratic_spacing
#print axioms scaled_spacing
end Arxiv.«2211.10788».PrimeRotation
