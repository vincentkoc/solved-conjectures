import ThetaHorizontalUnitWave
import ThetaHorizontalTable

/-! Rounding a prefix and omitting its first block costs at most twice the mesh size. -/
namespace Arxiv.«2501.03234».ThetaHorizontalPrefixGrid
open Finset ThetaAdditiveReciprocity ThetaHorizontalFourthMoment ThetaHorizontalUnitWave
noncomputable section
variable {L : ℕ} [NeZero L]

theorem denominators_Ioc (n : ℕ) : denominators n=Ioc 0 n := by
  ext d
  simp only [denominators,mem_image,mem_range,mem_Ioc]
  constructor
  · rintro ⟨a,h,rfl⟩;omega
  · rintro ⟨h₁,h₂⟩;exact ⟨d-1,by omega,by omega⟩

theorem wave_le (s : Finset ℕ) (j : ℕ) (t : ZMod L) : ‖wave s j t‖ ≤ (s.card:ℝ) := by
  exact (norm_sum_le ..).trans (by simp)

theorem split {D n : ℕ} (h : D≤n) (j : ℕ) (t : ZMod L) :
    wave (Ioc 0 n) j t=wave (Ioc 0 D) j t+wave (Ioc D n) j t := by
  unfold wave
  rw [←Ioc_union_Ioc_eq_Ioc (Nat.zero_le D) h,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem round {D N : ℕ} (hD : 0<D) (hDN : D≤N) (hd : ∀ d∈range N,4*(d+1)∣L)
    (u : (ZMod L)ˣ) (j : ℤ) :
    ‖horizontal (u:ZMod L).val N j‖≤
      ‖wave (Ioc D (N/D*D)) j.natAbs (parameter u)‖+2*(D:ℝ) := by
  let n := N/D*D
  have hn : n≤N := Nat.div_mul_le_self ..
  have hDn : D≤n := by
    change D≤N/D*D
    simpa only [one_mul] using Nat.mul_le_mul_right D (show 1≤N/D from Nat.div_pos hDN hD)
  have hk := ThetaHorizontalTable.prefix_change (u:ZMod L).val n (N%D) (j.natAbs:ℤ)
  rw [show n+N%D=N by dsimp [n];rw [Nat.mul_comm,add_comm,Nat.mod_add_div]] at hk
  have hsplit := original (L:=L) (N:=n) (fun d h => hd d (mem_range.mpr ((mem_range.mp h).trans_le hn))) u j.natAbs
  rw [denominators_Ioc,split hDn] at hsplit
  have hs := norm_add_le (wave (Ioc 0 D) j.natAbs (parameter u)) (wave (Ioc D n) j.natAbs (parameter u))
  have hhead := wave_le (Ioc 0 D) j.natAbs (parameter u)
  simp only [Nat.card_Ioc,Nat.sub_zero] at hhead
  have htail : ((N%D:ℕ):ℝ)≤D := by exact_mod_cast (Nat.mod_lt N hD).le
  have htriangle := norm_sub_norm_le (horizontal (u:ZMod L).val N (j.natAbs:ℤ))
    (horizontal (u:ZMod L).val n (j.natAbs:ℤ))
  rw [←ThetaHorizontalTable.norm_natAbs]
  have htri := htriangle.trans hk
  rw [hsplit] at htri
  change _ ≤ ‖wave (Ioc D n) j.natAbs (parameter u)‖+2*(D:ℝ)
  linarith only [htri,hs,hhead,htail]

#print axioms round
end
end Arxiv.«2501.03234».ThetaHorizontalPrefixGrid
