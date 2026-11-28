import ThetaHorizontalMaximalMoments
import ThetaHorizontalShellSignal

/-! The cost of searching every signed multiplier and every prefix at moment order 2r. -/
namespace Arxiv.«2501.03234».ThetaHorizontalMomentCost
open Finset Real ThetaHorizontalCommonPeriod ThetaHorizontalThinClasses ThetaHorizontalShellSignal
open ThetaHorizontalBlockMoment
noncomputable section

def cost (r : ℕ) : ℝ := 33*(16*r+1)*(2:ℝ)^r*2^(2*r)

theorem finite {X M : ℕ} (r : ℕ) (hM : 0<M) (hXM : 8*M≤X) :
    ((bad X M).card:ℝ)/(period (2*X)).totient*(X:ℝ)^r ≤
      cost r*((period (2*X):ℕ):ℝ)/(period (2*X)).totient*
        (divisorMax ((2*X)^r):ℝ)^(2*r)*(M:ℝ)^(2*r+4)*X := by
  let D := mesh X M
  let L := period (2*X)
  let V := divisorMax ((2*X)^r)
  let A := ((bad X M).card:ℝ)
  obtain ⟨hD,_,hXD⟩ := mesh_bounds hM hXM
  change X≤16*M*D at hXD
  have hq : 2*X/D≤32*M := Nat.le_of_mul_le_mul_right (c:=D) (by
    have h := Nat.div_mul_le_self (2*X) D
    nlinarith only [h,hXD]) hD
  have hj : r*(M*X)/D≤16*r*M^2 := Nat.le_of_mul_le_mul_right (c:=D) (by
    have h := Nat.div_mul_le_self (r*(M*X)) D
    nlinarith only [h,Nat.mul_le_mul_left (r*M) hXD]) hD
  have hq' : ((2*X/D+1:ℕ):ℝ)≤33*M := by exact_mod_cast (show 2*X/D+1≤33*M by omega)
  have hj' : ((r*(M*X)/D+1:ℕ):ℝ)≤(16*(r:ℝ)+1)*(M:ℝ)^2 := by
    have hm : 1≤M^2 := Nat.one_le_pow 2 M hM
    exact_mod_cast (show r*(M*X)/D+1≤(16*r+1)*M^2 by nlinarith only [hj,hm])
  have H := ThetaHorizontalMaximalMoments.finite (L:=L) (D:=D) (R:=2*X) (J:=M*X) r hD
    (fun _ h => supports h) (T:=(X:ℝ)/(2*M)) (by positivity)
  change A*((X:ℝ)/(2*M))^(2*r) ≤ _ at H
  have HB : A*((X:ℝ)/(2*M))^(2*r) ≤ (33*M)*(M*X)*
      ((L:ℝ)*((16*(r:ℝ)+1)*(M:ℝ)^2)*((V:ℝ)^(2*r)*(2*X:ℝ)^r)) := by
    apply H.trans
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    gcongr
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hX : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hφ : (0:ℝ)<L.totient := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos L))
  have HE : ((X:ℝ)/(2*M))^(2*r)*(2*(M:ℝ))^(2*r)=(X:ℝ)^(2*r) := by
    rw [←mul_pow,div_mul_cancel₀ _ (by positivity)]
  have HC := mul_le_mul_of_nonneg_right HB (show (0:ℝ)≤(2*(M:ℝ))^(2*r) by positivity)
  rw [mul_assoc A,HE] at HC
  have HD : A*(X:ℝ)^r≤cost r*(L:ℝ)*(V:ℝ)^(2*r)*(M:ℝ)^(2*r+4)*X := by
    apply le_of_mul_le_mul_right (a:=(X:ℝ)^r) _ (by positivity)
    calc
      _ = A*(X:ℝ)^(2*r) := by rw [two_mul,pow_add];ring
      _ ≤ _ := HC
      _ = _ := by unfold cost;rw [pow_add];simp only [mul_pow];ring
  change A/L.totient*(X:ℝ)^r≤cost r*(L:ℝ)/L.totient*(V:ℝ)^(2*r)*(M:ℝ)^(2*r+4)*X
  field_simp
  exact HD

#print axioms finite
end
end Arxiv.«2501.03234».ThetaHorizontalMomentCost
