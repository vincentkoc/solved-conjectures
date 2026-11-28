import ThetaTernaryPeriodicSpectrum
import ThetaTernaryConductorLoss

/-! Exact spectrum of the average canonical theta-marked summand as the prime
target varies. Higher prime powers are invisible and squarefree factors multiply. -/
namespace Arxiv.«2501.03234».ThetaPrimeSummandSpectrum
open Finset Filter Real ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaTernaryResidualProfile
open ThetaPrimitiveSpectrum ThetaTernaryPeriodicSpectrum ThetaPrimeTargetSummands ThetaDirichletRows
open ThetaTernaryPeriodicBias ThetaCalibratedCone ThetaFivePrimeMoment
open scoped Topology
noncomputable section
local instance (k : ℕ) : NeZero k.factorial := ⟨(Nat.factorial_pos k).ne'⟩

theorem transfer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hs : Squarefree q) {θ : ℝ} (h : Models θ) (hAP : ProgressionMangoldt) {L : ℂ}
    (hL : Tendsto (primeMeanC (fun n => symbol χ n*(residual n:ℂ))) atTop (𝓝 L)) :
    Tendsto (primeMeanC (fun n => symbol χ n*(summand θ n residual:ℂ))) atTop (𝓝 (factor q*L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/10
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨k,g,_,hg,hglobal,hlocal⟩ := h η hη
  let f := fun n => summand θ n residual
  let v := image k.factorial g
  let μ (w : ℕ → ℝ) := primeMeanC (fun n => symbol χ n*(w n:ℂ))
  obtain ⟨A,hA,hK⟩ := pair χ hχ hs hAP g hg
  have h₁ := ThetaPrimeMarkTransfer.global (f:=fun n => |residual n-g n|) (g:=fun _ => (0:ℝ))
    (w:=fun _ => (1:ℝ)) hη (by intros;norm_num) (by simpa only [sub_zero,sq_abs] using hglobal)
  have h₂ := ThetaPrimeMarkTransfer.eventual (f:=fun p => |f p-v p|) (g:=fun _ => (0:ℝ))
    (show 0<2*η by positivity) (by
      filter_upwards [hlocal,eventually_gt_atTop (2:ℕ)] with p hp hp' hprime
      simpa only [sub_zero,abs_abs] using hp (hprime.odd_of_ne_two (by omega)))
  have hz (X : ℕ) : primeMean (fun _ => (0:ℝ)) X=0 := by simp [primeMean]
  filter_upwards [h₁,h₂,Metric.tendsto_nhds.mp hA η hη,Metric.tendsto_nhds.mp hK η hη,
    Metric.tendsto_nhds.mp hL η hη] with X hg' hv' hA' hK' hL'
  simp only [one_mul,hz,sub_zero] at hg' hv'
  have hfg : dist (μ residual X) (μ g X)≤η := by
    rw [dist_eq_norm]
    exact (ThetaTernaryConductorLoss.compare χ residual g X).trans ((le_abs_self _).trans hg')
  have hfv : dist (μ f X) (μ v X)≤2*(2*η) := by
    rw [dist_eq_norm]
    exact (ThetaTernaryConductorLoss.compare χ f v X).trans ((le_abs_self _).trans hv')
  change dist (μ g X) A<η at hA'
  change dist (μ v X) (factor q*A)<η at hK'
  change dist (μ residual X) L<η at hL'
  have hAL : dist A L≤3*η := by
    have h₃ := dist_triangle4 A (μ g X) (μ residual X) L
    rw [dist_comm A (μ g X),dist_comm (μ g X) (μ residual X)] at h₃
    linarith only [h₃,hA',hfg,hL']
  have hKAL : dist (factor q*A) (factor q*L)≤3*η := by
    rw [dist_eq_norm] at hAL
    rw [dist_eq_norm,←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_factor q)).trans hAL
  have hh := dist_triangle4 (μ f X) (μ v X) (factor q*A) (factor q*L)
  change dist (μ f X) (factor q*L)<ε
  dsimp [η] at hK' hKAL hfv
  linarith only [hh,hK',hKAL,hfv,hε]

def limit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  if Squarefree q ∧ Odd q then factor q*coefficient χ else 0

theorem original {e : ℕ} (he : 32≤e) (h48 : e≤48) (hk : Kernel e) {β θ b C : ℝ}
    (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1) (ord : ThetaLocalPrimeCounts.Ordinary β)
    (hb : 0<b) (hC : 0<C) (h₃ : ThetaAlmostEqualPrimeTriples.Ordinary θ 3 b)
    (h₅ : FivePrimeUpper θ C) (hres : OrdinaryResidues θ) (hAP : ProgressionMangoldt)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1<q) :
    Tendsto (primeMeanC (fun p => symbol χ p*(summand θ p (fun a => (S a:ℝ)/a-log a/2):ℂ)))
      atTop (𝓝 (limit χ)) ∧ (limit χ≠0 ↔ Squarefree q ∧ Odd q ∧ χ.Odd) := by
  have hm : Models θ := fun _ hη => models he h48 hk hβ hθ htop ord hb hC h₃ h₅ hres hη
  obtain ⟨hF,hval⟩ := ThetaPrimitiveSpectrum.spectrum χ hχ hq hAP
  by_cases hs : Squarefree q
  · have hh := transfer χ hχ hs hm hAP hF
    by_cases ho : Odd q
    · simp only [limit,hs,ho,and_self,ite_true,true_and] at hh hval ⊢
      exact ⟨hh,by simpa only [mul_ne_zero_iff_left (factor_ne q)] using hval⟩
    · simp only [limit,hs,ho,and_false,ite_false,mul_zero,ne_eq,not_true_eq_false,false_and,
        iff_self,and_true] at hh ⊢
      exact hh
  · simp only [limit,hs,false_and,ite_false,ne_eq,not_true_eq_false,iff_self,and_true]
    exact ThetaTernaryConductorLoss.zero χ (by rwa [show χ.conductor=q from hχ]) (ThetaTernaryConductorLoss.predictor hm) hAP

#print axioms transfer
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeSummandSpectrum
