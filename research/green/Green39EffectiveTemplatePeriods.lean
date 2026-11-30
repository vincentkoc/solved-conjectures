import Green39PeriodVacancyBound
import Green39HalfSampleRemainder
import Green39PrimeWindowComparison

/-!
# Positive success at the prime window forces many small-boundary shifts

A prescribed template at cost at most k(log k+c) that works with fixed positive probability
has linearly many translations losing at most a constant times k elements.
-/

open Finset Real Filter Topology Green39TemplateLossProfile Green39PeriodVacancyBound
open Green39HalfSampleRemainder Green39RemoteDifferenceBound Green39PrimeVacancyVariance
open Green39PrimeWindowScales Green39PrimeWindowComparison Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39EffectiveTemplatePeriods

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

/-- Constants depend only on the window offset and the required success probability. -/
theorem many (c ρ : ℝ) (rp : 0<ρ) : ∃ D : ℕ, 0<D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k → ∀ T : Finset (ZMod p),
    (T.card:ℝ) ≤ k*(log k+c) → ρ≤chance (fun A => A+T=univ) k →
      (ρ*exp (-c)/4)*k ≤ (near T (D*k)).card := by
  obtain ⟨d,scalar⟩ := exists_nat_gt (-6*log (ρ*exp (-c)/72))
  let D := d+1
  have tail : 18*exp (-(D:ℝ)/6) < ρ*exp (-c)/4 := by
    have pos : 0<ρ*exp (-c)/72 := by positivity
    have small : -(D:ℝ)/6 < log (ρ*exp (-c)/72) := by
      dsimp [D];push_cast;linarith only [scalar]
    have := (lt_log_iff_exp_lt pos).mp small
    linarith only [this]
  refine ⟨D,Nat.succ_pos d,?_⟩
  have enough := (exp_loss c).eventually (lt_mem_nhds (show exp (-c)/2<exp (-c) by linarith [exp_pos (-c)]))
  filter_upwards [enough, (depleted c).eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (4:ℕ)] with k mass sparse big
  intro p inst hp root T size yes
  have kp : 0<k := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have sq : k^2≤p := root ▸ Nat.sqrt_le' p
  have sqr : (k:ℝ)^2≤p := by exact_mod_cast sq
  have top : p<(k+1)^2 := root ▸ Nat.lt_succ_sqrt' p
  have pn : p≤2*k^2 := by
    nlinarith only [top, Nat.mul_le_mul_right k big, big]
  change (1+(log k+c))/(k:ℝ)<1/4 at sparse
  have sparse' := (div_lt_iff₀ kr).mp sparse
  have twice : 2*T.card+k≤p := by exact_mod_cast (show 2*(T.card:ℝ)+k≤p by
    nlinarith only [sqr,size,mul_lt_mul_of_pos_left sparse' kr,kr.le])
  let P := chance (fun A => A+T=univ) k
  let n := p-T.card
  let M := meanCount p T.card k
  let R := remainder n k (k/2) (D*k)
  let H := ((near T (D*k)).card:ℝ)
  have ex := necessary hp T (by omega) k (k/2) (D*k) (by omega) (by omega) (by omega) (by omega)
  change P*M ≤ (1-P)*(H+R) at ex
  have r := half_bound (D:=D) big (by dsimp [n];omega : k≤n) (by dsimp [n];omega : n≤2*k^2)
  change R ≤ 18*k*exp (-(D:ℝ)/6) at r
  have m := critical_mean T k sq kp size (by linarith only [sparse])
  have ident : (k:ℝ)^2*exp (-(log k+c+correction c k)) = (k:ℝ)*exp (-c-correction c k) := by
    rw [show -(log k+c+correction c k) = -log k+(-c-correction c k) by ring,
      exp_add,exp_neg,exp_log kr];field_simp
  change (k:ℝ)^2*exp (-(log k+c+correction c k))≤M at m
  rw [ident] at m
  have mm : (k:ℝ)*(exp (-c)/2) ≤ M := (mul_le_mul_of_nonneg_left mass.le kr.le).trans m
  have rate : ρ*((k:ℝ)*(exp (-c)/2)) ≤ P*M := mul_le_mul yes mm (by positivity) (rp.le.trans yes)
  have nn : 0≤H+R := by dsimp [H,R,remainder];positivity
  have small : (1-P)*(H+R) ≤ H+R := by
    have p0 : 0≤P := rp.le.trans yes
    nlinarith only [mul_nonneg p0 nn]
  change (ρ*exp (-c)/4)*k≤H
  nlinarith only [rate,ex,small,r,mul_le_mul_of_nonneg_right tail.le kr.le]

#print axioms many

end Green39EffectiveTemplatePeriods
