import Green39ReflectedMean
import Green39UniformCatalogue

/-! # Concentration of the critical fixed-size cyclic difference set -/

open Filter Topology Finset Real Green39UniformCatalogue Green39ReflectedMean
open Green39CatalogueTails Green39SampledHoleMeans Green39IndependentSliceProbability
open Green39SliceExtensions Green39CyclicAffineCatalogue
open scoped Classical Pointwise

namespace Green39TypicalDifferenceSet

theorem chance_mono {G : Type*} [Fintype G] (k : ℕ) {P Q : Finset G → Prop}
    (imp : ∀ A, P A → Q A) : chance P k ≤ chance Q k := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A h
  obtain ⟨size,p⟩ := mem_good.mp h
  exact mem_good.mpr ⟨size,imp A p⟩

theorem mean_limit : Tendsto (fun k : ℕ => exp (-1+3/((k:ℝ)+1))) atTop (𝓝 (exp (-1))) := by
  have top : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have lim := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop top
  simpa only [Function.comp_def,add_zero] using Real.continuous_exp.continuousAt.tendsto.comp (lim.const_add (-1))

theorem upper_tail {ε η : ℝ} (he : 0<ε) (hp : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      chance (fun A => (exp (-1)+ε)*p ≤ holes (reflect p) A) k < η := by
  have bp : 0<ε^2/32 := by positivity
  have decay := polynomial_decay 0 bp
  simp only [pow_zero,one_mul] at decay
  filter_upwards [decay.eventually_lt_const hp,mean_limit.eventually_lt_const
    (show exp (-1) < exp (-1)+ε/2 by linarith),eventually_ge_atTop (1:ℕ)] with k small low pos
  intro p _ eq
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have fit : k≤Fintype.card (ZMod p) := by simp [←eq,Nat.sqrt_le_self]
  have size : (k:ℝ)^2≤p := by exact_mod_cast (eq ▸ Nat.sqrt_le' p)
  have avg := (div_le_iff₀ pp).mp ((square_upper pos eq).trans low.le)
  have tk : (0:ℝ)<k := by exact_mod_cast pos
  have tail := finite_upper_tail (reflect p) fit (show 0≤ε*p/2 by positivity)
  have mono := chance_mono k (P:=fun A => (exp (-1)+ε)*p ≤ holes (reflect p) A)
    (Q:=fun A => ε*p/2 ≤ holes (reflect p) A-meanHoles (reflect p) k)
    (by intro A h;linarith only [h,avg])
  have exponent := square_exponent (ε:=ε) (c:=(1:ℝ)) tk zero_lt_one size
  simp only [one_pow,mul_one] at exponent
  apply mono.trans_lt (tail.trans_lt _)
  exact (exp_le_exp.mpr (by simpa using exponent)).trans_lt small

#print axioms chance_mono
#print axioms mean_limit
#print axioms upper_tail

end Green39TypicalDifferenceSet
