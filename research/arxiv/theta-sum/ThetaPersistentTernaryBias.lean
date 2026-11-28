import ThetaTernaryTargetClasses

/-! Two reduced progressions exhibit persistent, separated means for every
large odd target and the original signed theta residual. -/
namespace Arxiv.«2501.03234».ThetaPersistentTernaryBias
open Finset Filter ThetaCharacterPrimeMeans ThetaCharacterCoefficient ThetaNaturalPrimeMeans
open ThetaTernaryResidualProfile ThetaPrimeTargetSummands ThetaTernaryPeriodicBias ThetaOddTargetProfiles
open ThetaTernaryTargetClasses ThetaFivePrimeMoment ThetaCalibratedCone ThetaDiagonalConstant
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

def Region (r : ℕ) (P : ℕ → Prop) := ∃ M a : ℕ,0<M ∧ 6∣M ∧ a<M ∧ a.Coprime M ∧ a%3=r ∧
  ∀ᶠ n : ℕ in atTop,Odd n → n%M=a → P n

theorem original {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C ε : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ) (hAP : ProgressionMangoldt) (hε : 0<ε) :
    let f (p : ℕ) := summand θ p (fun a => (S a:ℝ)/a-Real.log a/2)
    Region 1 (fun n => diagonalConstant+characterConstant/3-ε<f n) ∧
    Region 2 (fun n => f n<diagonalConstant-characterConstant/3+ε) ∧ 0<characterConstant := by
  let f := fun p => summand θ p ThetaCharacterPrimeMeans.residual
  have hm : Models θ := fun _ hη => models he h48 hk hβ hθ htop ord hb hC h₃ h₅ hres hη
  have hf : Approx f := by
    intro η hη
    obtain ⟨k,g,_,_,_,h⟩ := hm _ (half_pos hη)
    refine ⟨k,image k.factorial g,?_⟩
    filter_upwards [h] with n hn ho
    rw [period g n]
    simpa only [show 2*(η/2)=η by ring] using hn ho
  have hneg : Approx (fun p => -f p) := by
    intro η hη
    obtain ⟨k,g,h⟩ := hf η hη
    refine ⟨k,fun a => -g a,?_⟩
    filter_upwards [h] with n hn ho
    simpa only [neg_sub_neg,abs_sub_comm] using hn ho
  obtain ⟨h₁,h₂,hpos⟩ := ThetaTernaryClassMeans.original he h48 hk hβ hθ htop ord hb hC h₃ h₅ hres hAP
  change Tendsto (classMean 1 f) atTop _ at h₁
  change Tendsto (classMean 2 f) atTop _ at h₂
  have hn : Tendsto (classMean 2 (fun p => -f p)) atTop (𝓝 (-(diagonalConstant-characterConstant/3))) := by
    apply h₂.neg.congr'
    filter_upwards with X
    simp only [classMean,sum_neg_distrib,neg_div]
  have hw := refinement hf hAP (by decide : 1<3) (by decide) h₁
    (show diagonalConstant+characterConstant/3-ε<_ by linarith)
  obtain ⟨M,a,hM,h₆,ha,hcop,hr,h⟩ := refinement hneg hAP (by decide : 2<3) (by decide) hn
    (show -(diagonalConstant-characterConstant/3+ε)<_ by linarith)
  refine ⟨hw,⟨M,a,hM,h₆,ha,hcop,hr,?_⟩,hpos⟩
  filter_upwards [h] with n hh ho hc
  exact neg_lt_neg_iff.mp (hh ho hc)

#print axioms original
end
end Arxiv.«2501.03234».ThetaPersistentTernaryBias
