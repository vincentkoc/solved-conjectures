import ThetaHardyHeightScale
import ThetaHardyRowPrediction

/-! At height five times the square root, every misclassified row has size at most eleven square roots. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySignedTailCutoff
open ThetaHardyHeightScale ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyRowPrediction
open ThetaExtremeHardyLabels

theorem scales {p : ℕ} (pr : p.Prime) : cap p 5<p ∧ 2*(cap p 5)^2<p ∧
    6*(cap p 5:ℝ)^2≤p ∧ (cost p:ℝ)+(p:ℝ)/(cap p 5+1:ℕ)≤11*√(p:ℝ) := by
  let H := cap p 5
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.pos
  have rt : (1:ℝ)≤√(p:ℝ) := by
    exact (Real.le_sqrt (by norm_num) pp.le).mpr (by simpa using (show (1:ℝ)≤p by exact_mod_cast pr.pos))
  have sq := Real.sq_sqrt pp.le
  have l : (H:ℝ)≤√(p:ℝ)/5 := Nat.floor_le (by positivity)
  have u : √(p:ℝ)/5<(H:ℝ)+1 := Nat.lt_floor_add_one _
  have big : 25*(H:ℝ)^2≤p := by nlinarith only [sq,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) H) l 2]
  have hs : 2*(H:ℝ)^2<p := by linarith
  have small : 2*H^2<p := by exact_mod_cast hs
  have hp : H<p := by nlinarith only [small,Nat.zero_le ((H-1)^2),Nat.le_mul_self H]
  have nr : (p.sqrt:ℝ)≤√(p:ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) pp.le).mpr
    exact_mod_cast (show p.sqrt^2≤p by simpa [pow_two] using Nat.sqrt_le p)
  have bound : (p:ℝ)/(H+1:ℕ)≤5*√(p:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith only [sq,mul_le_mul_of_nonneg_right u.le (sqrt_nonneg (p:ℝ))]
  refine ⟨hp,small,by nlinarith only [big,sq_nonneg (H:ℝ)],?_⟩
  change ((4*p.sqrt+2:ℕ):ℝ)+(p:ℝ)/(H+1:ℕ)≤_
  push_cast at bound ⊢
  linarith

theorem mistakes {p : ℕ} [Fact p.Prime] (hp : p%2=1) (h : ℕ)
    (bad : h∈above p (5*√(p:ℝ)) \ predicted p (cap p 5) ∨
      h∈predicted p (cap p 5) \ above p (5*√(p:ℝ))) : |(S' h p:ℝ)|≤11*√(p:ℝ) := by
  rcases bad with b|b
  · obtain ⟨a,n⟩ := mem_sdiff.mp b
    by_contra! large
    rw [predicted_prime] at n
    exact n (outer hp (scales (Fact.out : p.Prime)).2.2.2 (mem_filter.mpr ⟨(mem_filter.mp a).1,large⟩))
  · obtain ⟨a,n⟩ := mem_sdiff.mp b
    rw [predicted_prime] at a
    obtain ⟨z,_,rfl⟩ := mem_image.mp a
    have small := le_of_not_gt (fun high => n (mem_filter.mpr ⟨source_mem hp _,high⟩))
    linarith only [small,sqrt_nonneg (p:ℝ)]

end Arxiv.«2501.03234».ThetaHardySignedTailCutoff
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailCutoff.scales
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailCutoff.mistakes
