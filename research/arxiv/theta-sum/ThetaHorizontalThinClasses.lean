import ThetaHorizontalGridExceptions
import ThetaHorizontalCommonPeriod

/-! A power-saving unit-class estimate, uniform in the witness length and multiplier. -/
namespace Arxiv.«2501.03234».ThetaHorizontalThinClasses
open Finset ThetaHorizontalGridExceptions ThetaHorizontalCommonPeriod ThetaHorizontalBlockMoment
noncomputable section

def mesh (X M : ℕ) := X/(8*M)
def bad (X M : ℕ) := exceptional (period (2*X)) (mesh X M) (2*X) (M*X) ((X:ℝ)/(2*M))

theorem mesh_bounds {X M : ℕ} (hM : 0<M) (hXM : 8*M≤X) :
    0 < mesh X M ∧ mesh X M*(8*M)≤X ∧ X≤16*M*mesh X M := by
  have hb : 0<8*M := by omega
  have hD : 0 < mesh X M := Nat.div_pos hXM hb
  refine ⟨hD,Nat.div_mul_le_self ..,?_⟩
  have H := Nat.div_add_mod X (8*M)
  have hr := Nat.mod_lt X hb
  have h : mesh X M+1≤2*mesh X M := by omega
  have HH := Nat.mul_le_mul_left (8*M) h
  change 8*M*(X/(8*M))+X%(8*M)=X at H
  change 8*M*(X/(8*M)+1)≤8*M*(2*(X/(8*M))) at HH
  unfold mesh
  nlinarith only [H,hr,HH]

theorem proportion {X M : ℕ} (hM : 0<M) (hXM : 8*M≤X) :
    ((bad X M).card:ℝ)/(period (2*X)).totient ≤
      69696*((period (2*X):ℕ):ℝ)/(period (2*X)).totient*divisorMax (2*X)*(M:ℝ)^8/X := by
  let D := mesh X M
  obtain ⟨hD,_,hXD⟩ := mesh_bounds hM hXM
  change X≤16*M*D at hXD
  have hq : 2*X/D≤32*M := Nat.le_of_mul_le_mul_right (c:=D) (by
    have h := Nat.div_mul_le_self (2*X) D
    nlinarith only [h,hXD]) hD
  have hj : 2*(M*X)/D≤32*M^2 := Nat.le_of_mul_le_mul_right (c:=D) (by
    have h := Nat.div_mul_le_self (2*(M*X)) D
    nlinarith only [h,Nat.mul_le_mul_left (2*M) hXD]) hD
  have hq' : ((2*X/D+1:ℕ):ℝ)≤33*M := by exact_mod_cast (show 2*X/D+1≤33*M by omega)
  have hj' : ((2*(M*X)/D+1:ℕ):ℝ)≤33*(M:ℝ)^2 := by
    have hm : 1≤M^2 := Nat.one_le_pow 2 M hM
    exact_mod_cast (show 2*(M*X)/D+1≤33*M^2 by omega)
  let L := period (2*X)
  let V := divisorMax (2*X)
  let A := ((bad X M).card:ℝ)
  have H := ThetaHorizontalGridExceptions.bound L (D:=D) (R:=2*X) (J:=M*X) hD (fun _ h => supports h)
    (T:=(X:ℝ)/(2*M)) (by positivity)
  change A*((X:ℝ)/(2*M))^4 ≤ _ at H
  have HB : A*((X:ℝ)/(2*M))^4 ≤ (33*M)*(M*X)*((L:ℝ)*(2*X)^2*V*(33*(M:ℝ)^2)) := by
    apply H.trans
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    gcongr
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hX : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hφ : (0:ℝ)<L.totient := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos L))
  change A/L.totient≤69696*(L:ℝ)/L.totient*V*(M:ℝ)^8/X
  have HC := mul_le_mul_of_nonneg_right HB (show (0:ℝ)≤(2*(M:ℝ))^4 by positivity)
  have HE : ((X:ℝ)/(2*M))^4*(2*(M:ℝ))^4=(X:ℝ)^4 := by field_simp
  rw [mul_assoc A,HE] at HC
  have HD : A*(X:ℝ)≤69696*L*V*(M:ℝ)^8 := by
    apply le_of_mul_le_mul_right (a:=(X:ℝ)^3) _ (by positivity)
    nlinarith only [HC]
  field_simp
  nlinarith only [HD]

#print axioms proportion
end
end Arxiv.«2501.03234».ThetaHorizontalThinClasses
