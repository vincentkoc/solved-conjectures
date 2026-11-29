import HosoyaCharacterPrimeFrequency

/-! Conditional frequency within the chosen arithmetic progression. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Filter Finset
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans Arxiv.«2501.03234».ThetaPrimeDensity
open scoped Topology Classical

noncomputable def inProgression (P : ℕ→Prop) (m r x : ℕ) : ℝ :=
  ((x.primesLE.filter P).card:ℝ)/(x.primesLE.filter (fun p => p ≡ r [MOD m])).card

theorem progression_frequency (hAP : ProgressionMangoldt) {m r : ℕ} (hm : 0 < m)
    (hr : r.Coprime m) : Tendsto (frequency (fun p => p ≡ r [MOD m])) atTop (𝓝 (1/(m.totient:ℝ))) := by
  have ha : (r%m).Coprime m := (Nat.mod_modEq r m).gcd_eq.trans hr
  have lim := class_prime_density hAP hm ha (Nat.mod_lt r hm)
  exact lim.congr fun _ => rfl

theorem relative_frequency {P : ℕ→Prop} {m r : ℕ} (hm : 0 < m) (hr : r.Coprime m)
    (hAP : ProgressionMangoldt) {k : ℕ}
    (f : Tendsto (frequency P) atTop (𝓝 (1/((2:ℝ)^k*m.totient)))) :
    Tendsto (inProgression P m r) atTop (𝓝 (1/(2:ℝ)^k)) := by
  have tot : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have h := f.div (progression_frequency hAP hm hr) (by positivity)
  rw [show 1/((2:ℝ)^k*m.totient)/(1/m.totient)=1/(2:ℝ)^k by field_simp] at h
  apply h.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with x hx
  have nz : (x.primeCounting:ℝ)≠0 := by exact_mod_cast hx.ne'
  change (_/(x.primeCounting:ℝ))/(_/(x.primeCounting:ℝ))=_
  unfold inProgression
  field_simp
  congr 3
  exact congrArg (fun d : DecidablePred (fun p : ℕ => p ≡ r [MOD m]) =>
    @Finset.filter ℕ _ d x.primesLE) (Subsingleton.elim _ _)

#print axioms progression_frequency
#print axioms relative_frequency
end Arxiv.«2211.10788».HosoyaCharacterWindows
