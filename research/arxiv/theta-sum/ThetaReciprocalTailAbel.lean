import ThetaNaturalPrimeMeans

/-! A discrete tail estimate from a Cesàro limit, using a telescoping reciprocal kernel. -/
namespace Arxiv.«2501.03234».ThetaReciprocalTailAbel
open Finset Filter Topology
noncomputable section

def w (n : ℕ) : ℝ := 1/((n:ℝ)*(n+1))
def meanError (b : ℕ → ℝ) (L : ℝ) (n : ℕ) := ∑ j∈range n,b j - n*L

theorem nonneg (n : ℕ) : 0 ≤ w n := by unfold w;positivity

theorem telescope {n : ℕ} (hn : 0<n) : w n=(n:ℝ)⁻¹-((n+1:ℕ):ℝ)⁻¹ := by
  have h := Nat.cast_pos (α:=ℝ).mpr hn
  unfold w;push_cast;field_simp;ring

theorem drop {n : ℕ} (hn : 0<n) :
    0 ≤ w n-w (n+1) ∧ ((n+1:ℕ):ℝ)*(w n-w (n+1)) ≤ 2*w n := by
  have h := Nat.cast_pos (α:=ℝ).mpr hn
  have E : w n-w (n+1)=2/((n:ℝ)*(n+1)*(n+2)) := by
    unfold w;push_cast;field_simp;ring
  rw [E];constructor
  · positivity
  · unfold w;push_cast;field_simp;nlinarith only [h]

theorem series {Y : ℕ} (hY : 0<Y) (M : ℕ) :
    ∑ i∈range M,w (Y+i)=(Y:ℝ)⁻¹-((Y+M:ℕ):ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,ih,telescope (show 0<Y+M by omega)]
    simp only [Nat.add_succ];ring

theorem abel (b : ℕ → ℝ) (L : ℝ) (Y M : ℕ) :
    ∑ i∈range M,(b (Y+i)-L)*w (Y+i)=
    meanError b L (Y+M)*w (Y+M)-meanError b L Y*w Y+
    ∑ i∈range M,meanError b L (Y+i+1)*(w (Y+i)-w (Y+i+1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : meanError b L (Y+M+1)=meanError b L (Y+M)+b (Y+M)-L := by
      unfold meanError;rw [sum_range_succ];push_cast;ring
    rw [sum_range_succ,ih,sum_range_succ,Nat.add_succ,h];ring

theorem finite {b : ℕ → ℝ} {L ε : ℝ} {Y : ℕ} (hY : 0<Y) (hε : 0 ≤ ε)
    (H : ∀ n≥Y,|meanError b L n| ≤ ε*n) (M : ℕ) :
    |∑ i∈range M,(b (Y+i)-L)*w (Y+i)| ≤ 4*ε/Y := by
  have hpos := Nat.cast_pos (α:=ℝ).mpr hY
  have endpoint (n : ℕ) (hn : Y≤n) : |meanError b L n*w n| ≤ ε/Y := by
    have hp := Nat.cast_pos (α:=ℝ).mpr (hY.trans_le hn)
    rw [abs_mul,abs_of_nonneg (nonneg n)]
    apply (mul_le_mul_of_nonneg_right (H n hn) (nonneg n)).trans
    unfold w
    calc ε*n*(1/((n:ℝ)*(n+1))) = ε/(n+1) := by field_simp
         _ ≤ _ := by gcongr;exact (show (Y:ℝ)≤n by exact_mod_cast hn).trans (by linarith)
  have term (n : ℕ) (hn : Y≤n) :
      |meanError b L (n+1)*(w n-w (n+1))| ≤ 2*ε*w n := by
    have d := drop (hY.trans_le hn)
    rw [abs_mul,abs_of_nonneg d.1]
    apply (mul_le_mul_of_nonneg_right (H _ (by omega)) d.1).trans
    linarith only [mul_le_mul_of_nonneg_left d.2 hε]
  have A := Finset.abs_sum_le_sum_abs (fun i => meanError b L (Y+i+1)*(w (Y+i)-w (Y+i+1))) (range M)
  have B := A.trans (sum_le_sum (fun i _ => term (Y+i) (by omega)))
  rw [←mul_sum,series hY] at B
  rw [abel]
  have E := abs_add_le (meanError b L (Y+M)*w (Y+M)-meanError b L Y*w Y)
    (∑ i∈range M,meanError b L (Y+i+1)*(w (Y+i)-w (Y+i+1)))
  have D := abs_sub (meanError b L (Y+M)*w (Y+M)) (meanError b L Y*w Y)
  have hz : 0 ≤ ε*((Y+M:ℕ):ℝ)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at *
  linarith only [E,D,B,endpoint (Y+M) (by omega),endpoint Y le_rfl,hz]

#print axioms finite
end
end Arxiv.«2501.03234».ThetaReciprocalTailAbel
