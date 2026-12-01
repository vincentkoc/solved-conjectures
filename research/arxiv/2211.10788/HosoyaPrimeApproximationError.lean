import HosoyaPrimeApproximationForm

/-! An explicit error bound for the norm of the nearest numerator and its approximation constant. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Real

theorem sqrt_five_bounds : 2<sqrt 5 ∧ sqrt 5<3 := by
  have h:=Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  have p:=Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem score_nonneg (b : Bool) (p : ℕ) : 0≤ score b p := by unfold score;positivity

theorem closest_distance (b : Bool) (p : ℕ) :
    |(closest b p:ℝ)-slope b*p|≤1/2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

theorem signed_error (b : Bool) (p : ℕ) (a : ℤ) :
    |(coordinate b p a:ℝ)-sqrt 5*p|=22*|(a:ℝ)-slope b*p| := by
  rw [coordinate_error,abs_mul,abs_mul]
  cases b <;> simp [orient]

theorem closest_positive (b : Bool) {p : ℕ} (hp : 6≤p) : 0≤coordinate b p (closest b p) := by
  have e:=signed_error b p (closest b p)
  have d:=closest_distance b p
  have lb:=neg_abs_le ((coordinate b p (closest b p):ℝ)-sqrt 5*p)
  have fp : 6≤(p:ℝ) := by exact_mod_cast hp
  exact_mod_cast (show (0:ℝ)≤coordinate b p (closest b p) by
    nlinarith only [lb,e,d,fp,mul_nonneg (sub_nonneg.mpr sqrt_five_bounds.1.le) (show 0≤(p:ℝ) by positivity)])

theorem accuracy (b : Bool) (p : ℕ) (a : ℤ) :
    |(|form p a|:ℝ)-sqrt 5*((p:ℝ)*|(a:ℝ)-slope b*p|)| ≤ 11*((a:ℝ)-slope b*p)^2 := by
  let d:ℝ:=(a:ℝ)-slope b*p
  let y:ℝ:=(orient b:ℝ)*sqrt 5*p*d
  have err:=form_identity b p a
  change (form p a:ℝ)=11*d^2+y at err
  have value : |y|=sqrt 5*((p:ℝ)*|d|) := by
    dsimp [y]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg 5),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    cases b <;> simp [orient] <;> ring
  change |(|(form p a:ℝ)|)-sqrt 5*((p:ℝ)*|d|)|≤11*d^2
  rw [←value]
  have one:=abs_sub_abs_le_abs_sub (form p a:ℝ) y
  have two:=abs_sub_abs_le_abs_sub y (form p a:ℝ)
  rw [abs_sub_comm y (form p a:ℝ)] at two
  have h : |(form p a:ℝ)-y|=11*d^2 := by rw [err,add_sub_cancel_right,abs_of_nonneg (by positivity)]
  rw [h] at one two
  apply abs_le.mpr
  constructor <;> linarith

theorem score_accuracy (b : Bool) {p : ℕ} (hp : 0<p) :
    |(|form p (closest b p)|:ℝ)-sqrt 5*score b p|≤11*(score b p/(p:ℝ))^2 := by
  have e : score b p/(p:ℝ)=|(closest b p:ℝ)-slope b*p| := by
    unfold score;field_simp
  rw [e,sq_abs]
  exact accuracy b p _

#print axioms score_accuracy
end Arxiv.«2211.10788».PrimeApproximation
