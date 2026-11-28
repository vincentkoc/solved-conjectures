import ThetaTernaryResidualProfile
import ThetaPrimeMarkTransfer

/-! Prime targets detect the nonconstant ternary summand profile. -/
namespace Arxiv.«2501.03234».ThetaPrimeTargetSummands
open Finset Filter Real ThetaPrimeMarkTransfer ThetaTernaryResidualProfile
open ThetaTernaryPeriodicBias ThetaCharacterThree ThetaCharacterPrimeMeans ThetaCharacterCoefficient
open ThetaNaturalPrimeMeans ThetaPeriodMeans ThetaConditionalRows ThetaCalibratedCone
open ThetaFivePrimeMoment ThetaDiagonalConstant
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

/-- The only model hypothesis involves ordinary prime means and a pointwise
error on odd targets from the companion near-central ternary transfer. -/
def Models (θ : ℝ) := ∀ η : ℝ,0<η → ∃ k : ℕ, ∃ g : ℕ → ℝ, 3∣k.factorial ∧ OnMod k.factorial g ∧
  (∀ᶠ X : ℕ in atTop,(∑ p∈Nat.primesLE X,(residual p-g p)^2)≤η^2*X.primeCounting) ∧
  ∀ᶠ n : ℕ in atTop,Odd n → |summand θ n residual-image k.factorial g n|≤2*η

theorem transfer {θ scale L : ℝ} (h : Models θ) (hAP : ProgressionMangoldt) (hscale : 1≤ scale)
    (w : ℕ → ℝ) (hw : ∀ p,|w p|≤1) (hw₃ : OnMod 3 w)
    (hev : ∀ k : ℕ,3∣k.factorial → ∀ g : ℕ → ℝ,
      scale*unitMean k.factorial (fun n => w n*image k.factorial g n)=unitMean k.factorial (fun n => w n*g n))
    (hL : Tendsto (primeMean (fun p => w p*residual p)) atTop (𝓝 L)) :
    Tendsto (primeMean (fun p => w p*summand θ p residual)) atTop (𝓝 (L/scale)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/10
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨k,g,hk,hg,hglobal,hlocal⟩ := h η hη
  have hwM := onMod_lift hk hw₃
  have hwg : OnMod k.factorial (fun p => w p*g p) := fun p => congrArg₂ (·*·) (hwM p) (hg p)
  have hwk : OnMod k.factorial (fun p => w p*image k.factorial g p) :=
    fun p => congrArg₂ (·*·) (hwM p) (period g p)
  have hrow := eventual (f:=fun n => w n*summand θ n residual)
    (g:=fun n => w n*image k.factorial g n) (show 0<2*η by positivity) (by
      filter_upwards [hlocal,eventually_gt_atTop (2:ℕ)] with p hp hp' hpr
      rw [←mul_sub,abs_mul]
      simpa only [one_mul] using mul_le_mul (hw p) (hp (hpr.odd_of_ne_two (by omega)))
        (abs_nonneg _) zero_le_one)
  have hmodel := global hη hw hglobal
  have hwglim := Metric.tendsto_nhds.mp (periodic_prime_mean hAP hwg) η hη
  have hwklim := Metric.tendsto_nhds.mp (periodic_prime_mean hAP hwk) η hη
  filter_upwards [hrow,hmodel,hwglim,hwklim,Metric.tendsto_nhds.mp hL η hη] with X hr hm hg' hk' hL'
  simp only [Real.dist_eq] at hg' hk' hL' ⊢
  let B := unitMean k.factorial (fun n => w n*g n)
  let D := unitMean k.factorial (fun n => w n*image k.factorial g n)
  have hB : |B-L|≤3*η := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hm
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hg'
    obtain ⟨h₅,h₆⟩ := abs_lt.mp hL'
    dsimp [B]
    exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃,h₄,h₅,h₆],by linarith only [h₁,h₂,h₃,h₄,h₅,h₆]⟩
  have hscale₀ : 0<scale := by linarith
  have hD : D=B/scale := (eq_div_iff hscale₀.ne').mpr (by rw [mul_comm];exact hev k hk g)
  have hd : |D-L/scale|≤3*η := by
    rw [hD,←sub_div,abs_div,abs_of_pos hscale₀,div_le_iff₀ hscale₀]
    exact hB.trans (le_mul_of_one_le_right (by positivity) hscale)
  obtain ⟨ha,hb⟩ := abs_le.mp hr
  obtain ⟨hc,hd'⟩ := abs_lt.mp hk'
  obtain ⟨he,hf⟩ := abs_le.mp hd
  dsimp [D] at he hf
  apply abs_lt.mpr
  dsimp [η] at ha hb hc hd' he hf
  exact ⟨by linarith only [ha,hc,he,hε],by linarith only [hb,hd',hf,hε]⟩

theorem means {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => summand θ p residual)) atTop (𝓝 diagonalConstant) ∧
    Tendsto (primeMean (fun p => (chi p:ℝ)*summand θ p residual)) atTop (𝓝 (characterConstant/3)) := by
  constructor
  · have hh := transfer h hAP (le_refl (1:ℝ)) (fun _ => (1:ℝ)) (by intros;norm_num)
      (fun _ => rfl) (fun k _ g => by simpa only [one_mul] using principal (M:=k.factorial) g)
      (L:=diagonalConstant) (by simpa only [one_mul,ThetaCharacterPrimeMeans.residual] using S_second_order_prime_mean hAP)
    simpa only [one_mul,div_one] using hh
  · apply transfer h hAP (show (1:ℝ)≤3 by norm_num) (fun p => (chi p:ℝ))
    · intro p;unfold chi;split_ifs <;> norm_num
    · intro p;simp [chi]
    · exact fun _ hm g => twisted hm g
    · exact prime_character_exact hAP

#print axioms transfer
#print axioms means
end
end Arxiv.«2501.03234».ThetaPrimeTargetSummands
