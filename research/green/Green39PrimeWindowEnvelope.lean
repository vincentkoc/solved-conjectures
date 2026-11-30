import Green39PrimeWindowComparison

/-!
# An upper covering envelope at every prime order

Keeping the centre template fixed before sampling produces a k log k window.
-/

open Real Filter Topology Finset Green39PrimeVacancyVariance Green39PrimeCoverChance
open Green39PrimeWindowComparison Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39PrimeWindowEnvelope

open Green39PrimeWindowScales

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

noncomputable def envelope (c : ℝ) := 2/(2+exp (-c))

private theorem limit (c : ℝ) :
    Tendsto (fun k : ℕ => ((1+2*((k:ℝ)+1))/k)/
      (((1+2*((k:ℝ)+1))/k)+exp (-c-correction c k))) atTop (𝓝 (envelope c)) := by
  simpa only [Pi.div_def,envelope] using scale_limit.div (scale_limit.add (exp_loss c))
    (by positivity : 2+exp (-c) ≠ 0)

theorem uniform (c ε : ℝ) (eps : 0<ε) : ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k → ∀ T : Finset (ZMod p),
    (T.card:ℝ) ≤ k*(log k+c) →
    chance (fun A => A+T=univ) k < envelope c+ε := by
  have small := (depleted c).eventually_lt_const (by norm_num : (0:ℝ)<1/2)
  have rate := (limit c).eventually_lt_const (show envelope c<envelope c+ε by linarith)
  filter_upwards [small,rate,eventually_ge_atTop (2:ℕ)] with k de frac two
  intro p inst pp sq T size
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have big : k^2≤p := sq ▸ Nat.sqrt_le' p
  have top : p<(k+1)^2 := sq ▸ Nat.lt_succ_sqrt' p
  have sqr : (k:ℝ)^2≤p := by exact_mod_cast big
  change (1+(log k+c))/(k:ℝ)<1/2 at de
  have half := (div_lt_iff₀ kr).mp de
  have roomr : (k:ℝ)+T.card < p := by nlinarith [mul_lt_mul_of_pos_right half kr]
  have room : k+T.card<p := by exact_mod_cast roomr
  have fit : 2*T.card≤p := by exact_mod_cast (show (2:ℝ)*T.card≤p by
    nlinarith [mul_lt_mul_of_pos_right half kr])
  have mean := critical_mean T k big (by omega) size (by linarith : (1+(log k+c))/(k:ℝ)<1)
  have ident : (k:ℝ)^2*exp (-(log k+c+correction c k)) = (k:ℝ)*exp (-c-correction c k) := by
    rw [show -(log k+c+correction c k) = -log k+(-c-correction c k) by ring,
      exp_add, exp_neg, exp_log kr];field_simp
  change (k:ℝ)^2*exp (-(log k+c+correction c k)) ≤ meanCount p T.card k at mean
  rw [ident] at mean
  let P := chance (fun A => A+T=univ) k
  let C := scale p T.card k
  let E := exp (-c-correction c k)
  let U := 1+2*((k:ℝ)+1)
  have ps : P*(meanCount p T.card k+C) ≤ C := success pp T fit k (by omega)
  have nonneg : 0≤P := by dsimp [P,chance];positivity
  have upper : C≤U := critical_scale top
  have cl : 0≤C := by dsimp [C,scale];positivity
  have ep : 0<E := exp_pos _
  have up : 0<U := by dsimp [U];positivity
  have first : P*(k*E+C) ≤ C :=
    (mul_le_mul_of_nonneg_left (by dsimp [E];linarith only [mean] : k*E+C ≤ meanCount p T.card k+C) nonneg).trans ps
  have sec : P ≤ U/(U+k*E) := by
    have z1 : 0<k*E+C := by positivity
    have z2 : 0<U+k*E := by positivity
    exact ((le_div_iff₀ z1).mpr first).trans ((div_le_div_iff₀ z1 z2).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right upper (mul_pos kr ep).le]))
  have eq : U/(U+k*E) = (U/k)/(U/k+E) := by field_simp
  rw [eq] at sec
  exact sec.trans_lt frac

#print axioms uniform

end Green39PrimeWindowEnvelope
