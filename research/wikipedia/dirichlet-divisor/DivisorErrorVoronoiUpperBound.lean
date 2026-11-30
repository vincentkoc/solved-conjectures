import DivisorErrorVoronoiAtSquare
/-! Consequence of the fixed-accuracy truncated Voronoï approximation for the original divisor error. -/
noncomputable section
open Filter Asymptotics Real
open scoped Topology
namespace DirichletDivisorProblem.VoronoiSmoothing

def FixedApproximation : Prop :=
  (fun x : ℝ => divisorError x - (x^(1/4:ℝ)/(π*sqrt 2))*polynomial (sqrt x))
    =O[atTop] fun x => x^(1/3:ℝ)

def logLoss (x : ℝ) := (1+log x)^2+1

theorem log_bound (approximation : FixedApproximation) :
    divisorError =O[atTop] fun x => x^(1/3:ℝ)*logLoss x := by
  obtain ⟨K,Kp,H⟩ := approximation.exists_pos
  obtain ⟨X,HX⟩ := eventually_atTop.mp H.bound
  apply isBigO_iff.mpr
  refine ⟨constant K,?_⟩
  filter_upwards [eventually_ge_atTop ((|X|+3)^2)] with x big
  have xp : 0 ≤ x := (sq_nonneg _).trans big
  let t := sqrt x
  have eq : t^2=x := sq_sqrt xp
  have tp : |X|+3 ≤ t := (Real.le_sqrt (by positivity) xp).mpr big
  have t2 : 2 ≤ t := by linarith [abs_nonneg X]
  have hu := width_le_one (show 1 ≤ t by linarith)
  have main := at_square t2 Kp.le (by
    intro s hs
    have sp : |X|+1 ≤ s := by linarith [hs.1]
    have s0 : 0 ≤ s := by linarith [abs_nonneg X]
    have sq : X ≤ s^2 := by nlinarith only [sq_nonneg (s-1),sp,le_abs_self X,abs_nonneg X]
    have V := HX (s^2) sq
    simpa only [Real.norm_eq_abs,Real.sqrt_sq s0,abs_of_nonneg (rpow_nonneg (sq_nonneg s) (1/3:ℝ)),amplitude] using V)
  have S : scale t=x^(1/3:ℝ) := by
    rw [←eq,scale,←rpow_natCast _ 2,←rpow_mul (sqrt_nonneg x)]
    norm_num
    rfl
  have L : logWeight t ≤ logLoss x := by
    have tx : 2*t ≤ x := by nlinarith only [eq,t2,mul_nonneg (by linarith : 0≤t) (sub_nonneg.mpr t2)]
    have A := Real.log_le_log (by linarith : 0<2*t) tx
    unfold logWeight logLoss
    exact add_le_add_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1≤2*t by linarith)]) (by linarith) 2) _
  have ck : 0 ≤ constant K := by unfold constant;positivity
  rw [eq,S] at main
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg xp _) (show 0 ≤ logLoss x by unfold logLoss;positivity))]
  exact main.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left L (mul_nonneg ck (rpow_nonneg xp _)))

theorem one_third (approximation : FixedApproximation) (ε : ℝ) (ep : 0 < ε) :
    divisorError =O[atTop] fun x => x^((1:ℝ)/3+ε) := by
  apply (log_bound approximation).trans
  apply isBigO_iff.mpr
  refine ⟨5,?_⟩
  have E := (isLittleO_log_rpow_atTop (show 0 < ε/2 by linarith)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [E,eventually_ge_atTop (1:ℝ)] with x bound one
  have xp : 0 < x := by linarith
  have Z : 0 ≤ log x := log_nonneg one
  simp only [Real.norm_eq_abs,abs_of_nonneg Z,abs_of_nonneg (rpow_nonneg xp.le _),one_mul] at bound
  have Y : 1 ≤ x^(ε/2) := one_le_rpow one (by linarith)
  have P : (x^(ε/2))^2=x^ε := by
    rw [←rpow_natCast _ 2,←rpow_mul xp.le]
    congr 1
    push_cast
    ring
  have L : logLoss x ≤ 5*x^ε := by
    unfold logLoss
    rw [←P]
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+log x) (by linarith : 1+log x ≤ 2*x^(ε/2)) 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) Y 2]
  have R := mul_le_mul_of_nonneg_left L (rpow_nonneg xp.le (1/3:ℝ))
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg xp.le _) (show 0 ≤ logLoss x by unfold logLoss;positivity)),abs_of_nonneg (rpow_nonneg xp.le _),rpow_add xp]
  rw [abs_of_nonneg (mul_nonneg (rpow_nonneg xp.le _) (rpow_nonneg xp.le _))]
  nlinarith only [R]

#print axioms DirichletDivisorProblem.VoronoiSmoothing.log_bound
#print axioms DirichletDivisorProblem.VoronoiSmoothing.one_third
end DirichletDivisorProblem.VoronoiSmoothing
