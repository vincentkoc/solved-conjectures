import Erdos478AnchoredPrimeMean
import Erdos478WeightedAnchorScale
import Erdos478SmallPrimeCollisionMass

/-! Compare the finite valuation cost with the square of the normalized height budget. -/
namespace Erdos478.AnchoredMass
open Real Filter Topology MaximalWindows
noncomputable section

theorem calibrated_cost {X B D : ℕ} {w : ℕ→ℝ} {K : ℝ} (large : 8≤X) (fit : B≤X)
    (pr : log 2/2*(X:ℝ)≤X.primeCounting*log X) (wp : 0<w X) (kp : 0≤K)
    (charge : 1+log (min B D:ℕ)≤K*w X) :
    2*B*(4*B+1)*log (6*((B:ℝ)+1))*(1+log (min B D:ℕ))/(X.primeCounting*log X)≤
      (40/log 2)*K*((B:ℝ)/weightedScale w X)^2 := by
  by_cases bz : B=0
  · simp [bz]
  have b1 : (1:ℝ)≤B := Nat.one_le_cast.mpr (by omega)
  have x8 : (8:ℝ)≤X := by exact_mod_cast large
  have xr : (1:ℝ)<X := by linarith
  have xp : (0:ℝ)<X := by linarith
  have lp := log_pos xr
  have bf : (B:ℝ)≤X := Nat.cast_le.mpr fit
  have arg : 6*((B:ℝ)+1)≤(X:ℝ)^2 := by nlinarith only [bf,x8,sq_nonneg ((X:ℝ)-4)]
  have logs := log_le_log (by positivity : 0<6*((B:ℝ)+1)) arg
  rw [log_pow] at logs
  have coef : 2*(B:ℝ)*(4*B+1)≤10*(B:ℝ)^2 := by
    have mul := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) B)
    nlinarith only [mul]
  have nn : 0≤log (6*((B:ℝ)+1)) := log_nonneg (by linarith only [b1])
  have major := mul_le_mul coef logs nn (show 0≤10*(B:ℝ)^2 by positivity)
  let num := 2*(B:ℝ)*(4*B+1)*log (6*((B:ℝ)+1))*(1+log (min B D:ℕ))
  have num_le : num≤20*B^2*log X*(K*w X) := by
    apply (mul_le_mul_of_nonneg_left charge (mul_nonneg (by positivity) nn)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg kp wp.le)
    exact major.trans_eq (by push_cast;ring)
  have l2 : 0<log 2 := by positivity
  have cp : 0<log 2/2*(X:ℝ) := by positivity
  have dd := cp.trans_le pr
  have sq := weighted_square (w:=w) (p:=X) (by omega) wp
  have sp := weighted_pos (w:=w) (p:=X) (by omega) wp
  calc num/(X.primeCounting*log X) ≤ (20*B^2*log X*(K*w X))/(X.primeCounting*log X) :=
         div_le_div_of_nonneg_right num_le dd.le
       _ ≤ (20*B^2*log X*(K*w X))/(log 2/2*(X:ℝ)) :=
         div_le_div_of_nonneg_left (by positivity) cp pr
       _ = (40/log 2)*K*((B:ℝ)/weightedScale w X)^2 := by
         field_simp
         linear_combination 40*K*sq

#print axioms calibrated_cost
end
end Erdos478.AnchoredMass
