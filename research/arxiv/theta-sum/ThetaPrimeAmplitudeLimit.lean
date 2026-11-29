import ThetaPrimeAmplitudeApproximation
import ThetaPrimeCharacterRMS

/-! Existence of a limiting normalized character amplitude along the prime conductors. -/
namespace Arxiv.«2501.03234».ThetaPrimeAmplitudeLimit
open Finset Real Filter Topology ThetaPrimeAmplitudeModel ThetaConductorPolynomials
open ThetaPrimeCharacterRMS
noncomputable section

def primes : Filter ℕ := atTop ⊓ principal {p : ℕ | p.Prime}
instance : NeBot primes := frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

def magnitude (p : ℕ) : ℝ := if h : p.Prime then
  let _ : Fact p.Prime := ⟨h⟩
  rms (p:=p) target
  else 0

theorem value {p : ℕ} [Fact p.Prime] : magnitude p=rms (p:=p) target := dif_pos Fact.out

theorem near {ε : ℝ} (he : 0<ε) : ∃ P : Poly,
    ∀ᶠ p in primes,|magnitude p-sqrt (amplitude P).re| ≤ ε := by
  obtain ⟨P,hP⟩ := ThetaPrimeAmplitudeApproximation.original (sq_pos_of_pos he)
  refine ⟨P,?_⟩
  rw [primes,eventually_inf_principal]
  filter_upwards [hP,ThetaPrimeCharacterRMS.stable P] with p hP hS
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  rw [value,←@hS this]
  exact close target (fun χ => eval χ P) he.le (@hP this)

theorem original : ∃ D : ℝ,Tendsto magnitude primes (𝓝 D) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨P,H⟩ := near (show 0<ε/3 by positivity)
  let c := sqrt (amplitude P).re
  refine ⟨{x | |x-c|≤ε/3},H,?_⟩
  intro x hx y hy
  change |x-c|≤ε/3 at hx
  change |y-c|≤ε/3 at hy
  have h := dist_triangle x c y
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm c y] at h
  rw [Real.dist_eq]
  linarith only [h,hx,hy,he]

#print axioms near
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeAmplitudeLimit
