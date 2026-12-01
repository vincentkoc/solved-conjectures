import HosoyaPrimeApproximationError
import HosoyaPrimeApproximationOrbits

/-! At sufficiently large prime denominators a one-sided distance test recognizes a whole term. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Real

theorem unit_score {b : Bool} {p : ℕ} (hp : 6≤p) {a : ℤ}
    (pos : 0≤coordinate b p a) (unit : |form p a|=1) :
    closest b p=a ∧ score b p≤1 := by
  let x:ℝ:=coordinate b p a
  let y:ℝ:=sqrt 5*p
  let d:ℝ:=|(a:ℝ)-slope b*p|
  have x0 : 0≤x := by dsimp [x];exact_mod_cast pos
  have fp : 6≤(p:ℝ) := by exact_mod_cast hp
  have p0 : 0≤(p:ℝ) := by positivity
  have y2 : 2*(p:ℝ)≤y := mul_le_mul_of_nonneg_right sqrt_five_bounds.1.le p0
  have n:=coordinate_square b p a
  have nreal : x^2-5*(p:ℝ)^2=44*(form p a:ℝ) := by dsimp [x];exact_mod_cast n
  have ys : y^2=5*(p:ℝ)^2 := by dsimp [y];rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have eq : |x-y| * (x+y)=44 := by
    have prod : (x-y)*(x+y)=44*(form p a:ℝ) := by nlinarith only [ys,nreal]
    have h:=congrArg abs prod
    have un : |(form p a:ℝ)|=1 := by exact_mod_cast unit
    rw [abs_mul,abs_mul,un,abs_of_nonneg (show 0≤x+y by linarith)] at h
    norm_num at h
    exact h
  have sub : |x-y|=22*d := signed_error b p a
  have d0 : 0≤d:=abs_nonneg _
  have hb:=mul_le_mul_of_nonneg_left (show 2*(p:ℝ)≤x+y by linarith) (show 0≤22*d by positivity)
  rw [sub] at eq
  have score1 : (p:ℝ)*d≤1 := by nlinarith only [hb,eq]
  have near : d<1/2 := by nlinarith only [score1,mul_nonneg (sub_nonneg.mpr fp) d0]
  have cl : closest b p=a := by
    apply round_eq_iff.mpr
    dsimp [d] at near
    rw [abs_lt] at near
    constructor <;> linarith
  exact ⟨cl,by simpa only [score,cl] using score1⟩

theorem diagonal_iff_unit (b : Bool) {p : ℕ} (hp : 6≤p) :
    diagonal b p ↔ |form p (closest b p)|=1 := by
  rw [diagonal_iff_oriented]
  constructor
  · rintro ⟨a,pos,un⟩
    rwa [(unit_score hp pos un).1]
  · intro un
    exact ⟨_,closest_positive b hp,un⟩

theorem score_of_diagonal (b : Bool) {p : ℕ} (hp : 6≤p) (h : diagonal b p) : score b p≤1 :=
  (unit_score hp (closest_positive b hp) ((diagonal_iff_unit b hp).mp h)).2

theorem score_at_prime (b : Bool) {p : ℕ} (hp : p.Prime) (big : 22≤p) :
    diagonal b p ↔ score b p<2 := by
  constructor
  · intro h
    linarith [score_of_diagonal b (by omega : 6≤p) h]
  · intro small
    by_contra miss
    have odd:=hp.odd_of_ne_two (by omega)
    have gap:=(norm_gap odd (closest b p)).resolve_left (fun h=>miss ((diagonal_iff_unit b (by omega)).mpr h))
    have h:=score_accuracy b (by omega : 0<p)
    have bd : score b p/(p:ℝ)≤1/11 := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0<p by omega) : (0:ℝ)<p)).mpr
      linarith [show (22:ℝ)≤p by exact_mod_cast big]
    have b0:=score_nonneg b p
    have sq:=sq_le_sq₀ (show 0≤ score b p/(p:ℝ) by positivity) (by norm_num : (0:ℝ)≤1/11)
    have err:=le_of_abs_le h
    have five : (5:ℝ)≤|(form p (closest b p):ℝ)| := by exact_mod_cast gap
    have s : sqrt 5<9/4 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    nlinarith only [err,five,sq.mpr bd,mul_nonneg (sub_nonneg.mpr s.le) b0,small]

#print axioms score_at_prime
end Arxiv.«2211.10788».PrimeApproximation
