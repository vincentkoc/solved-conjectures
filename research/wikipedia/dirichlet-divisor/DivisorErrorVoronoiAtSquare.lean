import DivisorErrorSmoothingCosts
/-! Transfer of the smoothed Voronoï sum to both sides of the canonical pointwise divisor error. -/
noncomputable section
open Real Set
namespace DirichletDivisorProblem.VoronoiSmoothing

def constant (K : ℝ) := 2*K+2+4*(1+|linearCoeff|)

theorem at_square {t K : ℝ} (tp : 2 ≤ t) (Kp : 0 ≤ K)
    (remainder : ∀ s ∈ Set.Icc (t-width t) (t+width t),
      |divisorError (s^2)-amplitude s*polynomial s| ≤ K*(s^2)^(1/3:ℝ)) :
    |divisorError (t^2)| ≤ constant K*scale t*logWeight t := by
  let h := width t
  let R := scale t
  let L := logWeight t
  have tp0 : 0<t := by linarith
  have hp : 0<h := width_pos tp0
  have hu : h≤1 := width_le_one (by linarith)
  have rp : 0≤R := rpow_nonneg tp0.le _
  have lp : 1≤L := by dsimp [L,logWeight];nlinarith only [sq_nonneg (1+log (2*t))]
  have right := (samples (show t < t+h by linarith)).1
  have left := (samples (show t-h < t by linarith)).2
  obtain ⟨v,hv,pv⟩ := right
  obtain ⟨u,hu',pu⟩ := left
  rw [show t+h-t=h by ring] at pv
  rw [show t-(t-h)=h by ring] at pu
  have u0 : 0<u := by linarith [hu'.1]
  have v0 := tp0.trans_le hv.1
  have v2 : v ≤ 2*t := by linarith [hv.2]
  have u2 : u ≤ 2*t := by linarith [hu'.2]
  have epsBound {s : ℝ} (hs : s ∈ Icc (t-h) (t+h)) (s0 : 0 ≤ s) (s2 : s ≤ 2*t) :
      |divisorError (s^2)-amplitude s*polynomial s| ≤ (2*K)*R*L := by
    apply (remainder s hs).trans
    have T := mul_le_mul_of_nonneg_left (residual_scale tp0 s0 s2) Kp
    have boost := mul_le_mul_of_nonneg_left lp (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Kp) rp)
    change K*(s^2)^_ ≤ K*(2*R) at T
    nlinarith only [T,boost]
  have EV := abs_le.mp (epsBound (s:=v) ⟨by linarith [hv.1],hv.2⟩ v0.le v2)
  have EU := abs_le.mp (epsBound (s:=u) ⟨hu'.1,by linarith [hu'.2]⟩ u0.le u2)
  have SV := sampled_cost (s:=v) tp0 v0.le v2 (show 1≤t+h by linarith) (show t+h≤2*t by linarith)
  have SU := sampled_cost (s:=u) tp0 u0.le u2 (show 1≤t by linarith) (show t≤2*t by linarith)
  have PV := mul_le_mul_of_nonneg_left pv (amplitude_bounds tp0 v0.le v2).1
  have PU := mul_le_mul_of_nonneg_left pu (amplitude_bounds tp0 u0.le u2).1
  have P := propagation_cost (t:=t) (by linarith)
  have V := around_square (t:=t) (h:=h) (by linarith) hp.le tp0 hv.1 v2 (by linarith [hv.2])
  have U := around_square (t:=t) (h:=h) (by linarith) hp.le u0 hu'.2 (by linarith) (by linarith [hu'.1])
  change amplitude v*level (t+h) h ≤ 2*R*L at SV
  change amplitude u*level t h ≤ 2*R*L at SU
  change 4*t*h*(2*log (2*t)+1+|linearCoeff|) ≤ (4*(1+|linearCoeff|))*R*L at P
  change |divisorError (t^2)| ≤ constant K*R*L
  unfold constant
  exact abs_le.mpr ⟨by nlinarith only [EU.1,PU,SU,P,U],by nlinarith only [EV.2,PV,SV,P,V]⟩

#print axioms DirichletDivisorProblem.VoronoiSmoothing.at_square
end DirichletDivisorProblem.VoronoiSmoothing
