import ThetaHardyCriticalMellin

/-! The critical window with the square-root weight assigned to all smaller rows. -/
noncomputable section
open Real Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCriticalFloor
open ThetaHardyLogTestRows (rows)
open ThetaHardyCriticalMellin (moment curve)
open ThetaSignedRowRemainder (evenRows)
open ThetaHardyPrimeExceptionFilter

def momentFloor (p : ℕ) (v : ℝ) :=
    (∑ h∈evenRows p,(S' h p:ℝ)*(max ((p:ℝ)^(1/2:ℝ)) |(S' h p:ℝ)|)^(v/log p))/((p:ℝ)*log p)

lemma row_bound (p h : ℕ) : |(S' h p:ℝ)|≤p := by
  have one : |S' h p|≤((Ico 1 p).card:ℤ) := by
    unfold S'
    exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_pow])
  exact_mod_cast one.trans (by simp)

lemma floor_weight {p : ℕ} (hp : 1<(p:ℝ)) (v : ℝ) :
    ((p:ℝ)^(1/2:ℝ))^(v/log p)=exp (v/2) := by
  have pp := zero_lt_one.trans hp
  rw [rpow_def_of_pos (rpow_pos_of_pos pp _),log_rpow pp]
  congr 1
  field_simp [(log_pos hp).ne']

theorem decompose {p : ℕ} (pr : p.Prime) (odd : p%2=1) (v : ℝ) :
    momentFloor p v=moment p v+exp (v/2)*((S p:ℝ)/((p:ℝ)*log p)-moment p 0) := by
  classical
  let M := exp (v/2)
  let w h := (S' h p:ℝ)
  let g h := |w h|^(v/log p)
  have hp := (show (1:ℝ)<p by exact_mod_cast pr.one_lt)
  have row (h : ℕ) : w h*(max ((p:ℝ)^(1/2:ℝ)) |w h|)^(v/log p)=
      M*w h+(if (p:ℝ)^(1/2:ℝ)< |w h| ∧ |w h|≤p then w h*g h-M*w h else 0) := by
    by_cases big : (p:ℝ)^(1/2:ℝ)< |w h|
    · rw [if_pos ⟨big,row_bound p h⟩,max_eq_right big.le]
      dsimp only [g];ring
    · rw [if_neg (fun z => big z.1),max_eq_left (le_of_not_gt big),floor_weight hp,add_zero,mul_comm]
  let den := (p:ℝ)*log p
  have part : (∑ h∈evenRows p,w h*(max ((p:ℝ)^(1/2:ℝ)) |w h|)^(v/log p))=
      M*(∑ h∈evenRows p,w h)+(∑ h∈rows p,w h*g h)-M*(∑ h∈rows p,w h) := by
    simp_rw [row]
    rw [sum_add_distrib,←sum_filter,←mul_sum,rows,sum_sub_distrib,←mul_sum]
    ring
  let : Fact p.Prime := ⟨pr⟩
  rw [ThetaEvenRowTransfer.original odd,Int.cast_sum, momentFloor,moment,moment]
  simp only [zero_div,rpow_zero,mul_one]
  change (∑ h∈evenRows p,w h*(max ((p:ℝ)^(1/2:ℝ)) |w h|)^(v/log p))/den=
    (∑ h∈rows p,w h*g h)/den+M*((∑ h∈evenRows p,w h)/den-(∑ h∈rows p,w h)/den)
  rw [part]
  ring

end Arxiv.«2501.03234».ThetaHardyCriticalFloor
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalFloor.decompose
