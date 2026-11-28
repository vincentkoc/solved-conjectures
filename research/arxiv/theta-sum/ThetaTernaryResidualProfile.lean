import ThetaTernaryPeriodicBias
import ThetaOddTargetProfiles
import ThetaPrimeSummandPrediction

/-! A continuous profinite odd-target profile for the centered theta mark
of one summand of a near-central ternary prime representation. -/
namespace Arxiv.«2501.03234».ThetaTernaryResidualProfile
open Finset Real Filter ThetaTernaryDeletion ThetaTernaryWindows ThetaTernarySummandApproximation
open ThetaFivePrimeMoment ThetaCalibratedCone ThetaCharacterPrimeMeans ThetaPrimeLaw
open ThetaOddTargetProfiles ThetaPeriodMeans ThetaTernaryPeriodicBias
noncomputable section

local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

def summand (θ : ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  first (window n θ) n g/(triples (window n θ) (window n θ) (window n θ) n).card

/-- Ordinary fixed-modulus ternary prime asymptotics, in normalized form.
Each finite test g is evaluated only on its residue representatives. -/
def OrdinaryResidues (θ : ℝ) := ∀ k : ℕ, ∀ g : ℕ → ℝ, ∀ ε : ℝ,0<ε →
  ∀ᶠ n : ℕ in atTop, Odd n →
    |summand θ n (fun p => g (p%k.factorial))-image k.factorial g n|≤ε

theorem models {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hAP : OrdinaryResidues θ) {η : ℝ} (hη : 0<η) :
    ∃ k : ℕ, ∃ g : ℕ → ℝ, 3∣k.factorial ∧ OnMod k.factorial g ∧
      (∀ᶠ X : ℕ in atTop,(∑ p∈Nat.primesLE X,(residual p-g p)^2)≤η^2*X.primeCounting) ∧
      ∀ᶠ n : ℕ in atTop, Odd n →
        |summand θ n residual-image k.factorial g n|≤2*η := by
  obtain ⟨T,V,hglob,h⟩ := ThetaPrimeSummandPrediction.joint he h48 hk hβ hθ htop ord
    hb hC h₃ h₅ hη (sq_pos_of_pos hη)
  let k := max T 3
  let g := residualModel T V
  have hper := onMod_lift (Nat.factorial_dvd_factorial (le_max_left T 3)) (residualModel_periodic T V)
  refine ⟨k,g,Nat.dvd_factorial (by decide) (le_max_right T 3),hper,hglob,?_⟩
  filter_upwards [h,hAP k g η hη] with n hn hh ho
  have h₁ := hn ho
  have h₂ := hh ho
  rw [show (fun p => g (p%k.factorial))=g from funext hper] at h₂
  have hnorm : |summand θ n (fun p => (S p:ℝ)/p-log p/2)-summand θ n g|≤η := by
    let N := (triples (window n θ) (window n θ) (window n θ) n).card
    by_cases hz : N=0
    · unfold summand
      change |_/((N:ℕ):ℝ)-_/((N:ℕ):ℝ)|≤η
      simp [hz]
      positivity
    · have hp : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      unfold summand
      rw [←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact h₁
  have hdist := dist_triangle (summand θ n (fun p => (S p:ℝ)/p-log p/2))
    (summand θ n g) (image k.factorial g n)
  simp only [Real.dist_eq] at hdist
  change |summand θ n (fun p => (S p:ℝ)/p-log p/2)-image k.factorial g n| ≤ _
  linarith only [hnorm,h₂,hdist]

theorem original {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hAP : OrdinaryResidues θ) :
    ∃ F : Target → ℝ, Continuous F ∧ ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop, ∀ hn : Odd n,
      |summand θ n (fun p => (S p:ℝ)/p-log p/2)-F (embed n hn)|≤ε := by
  apply extension
  intro ε hε
  obtain ⟨k,g,_,_,_,h⟩ := models he h48 hk hβ hθ htop ord hb hC h₃ h₅ hAP (half_pos hε)
  refine ⟨k,image k.factorial g,?_⟩
  filter_upwards [h] with n hn ho
  rw [period g n]
  change |summand θ n ThetaCharacterPrimeMeans.residual-image k.factorial g n|≤ε
  simpa only [show 2*(ε/2)=ε by ring] using hn ho

#print axioms models
#print axioms original
end
end Arxiv.«2501.03234».ThetaTernaryResidualProfile
