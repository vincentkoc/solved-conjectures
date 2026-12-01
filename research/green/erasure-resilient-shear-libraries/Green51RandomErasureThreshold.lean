import Green51RandomShearRateExponent
import Green51ResilientCorrectionThreshold

/-! # The noncritical erasure threshold for a uniformly sampled shear list -/

open scoped Pointwise

open Filter Real
open scoped Topology

namespace Green51ShearErasureCodes

theorem mean_positive {s : ℕ} (n d : ℕ) (positive : 0<s) : 0 < meanLow s n d := by
  have p : 0<(2^s-1:ℕ) := by have := Nat.one_lt_two_pow (n:=s) positive.ne';omega
  have m : 0 < mass n d := by rw [←mass_cast];exact_mod_cast mass_positive n d
  exact mul_pos (by exact_mod_cast p) m

theorem random_erasure_threshold (s n d : ℕ → ℕ) {R δ : ℝ}
    (pos : ∀ᶠ i in atTop,0<s i) (grow : Tendsto n atTop atTop)
    (interior : ∀ᶠ i in atTop,0<d i ∧ d i<n i ∧ d i≤n i/2)
    (rate : Tendsto (fun i => (s i:ℝ)/n i) atTop (𝓝 R))
    (fraction : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 δ)) :
    (R < 1-binEntropy δ/log 2 → Tendsto (fun i => success (s i) (n i) (d i)) atTop (𝓝 1)) ∧
    (1-binEntropy δ/log 2 < R → Tendsto (fun i => success (s i) (n i) (d i)) atTop (𝓝 0)) := by
  have gn : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have exponent := critical_exponent s n d pos grow interior rate fraction
  have log2 : 0<log 2 := log_pos (by norm_num)
  have mul : ∀ᶠ i in atTop,(n i:ℝ)*(log (meanLow (s i) (n i) (d i))/(n i:ℝ))=log (meanLow (s i) (n i) (d i)) := by
    filter_upwards [interior] with i h
    have hn : (n i:ℝ)≠0 := by exact_mod_cast (h.1.trans h.2.1).ne'
    field_simp
  have undo : ∀ᶠ i in atTop,exp (log (meanLow (s i) (n i) (d i)))=meanLow (s i) (n i) (d i) := by
    filter_upwards [pos] with i hi
    exact exp_log (mean_positive _ _ hi)
  obtain ⟨small,large⟩ := mass_threshold s n d pos
  constructor
  · intro below
    have sign : (R-1)*log 2+binEntropy δ<0 := by
      have h := (div_lt_iff₀ log2).mp (show binEntropy δ/log 2<1-R by linarith)
      linarith
    have decay := (gn.atTop_mul_neg sign exponent).congr' mul
    exact small ((tendsto_exp_atBot.comp decay).congr' undo)
  · intro above
    have sign : 0<(R-1)*log 2+binEntropy δ := by
      have h := (lt_div_iff₀ log2).mp (show 1-R<binEntropy δ/log 2 by linarith)
      linarith
    have rise := (gn.atTop_mul_pos sign exponent).congr' mul
    exact large ((tendsto_exp_atTop.comp rise).congr' undo)

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.mean_positive
#print axioms Green51ShearErasureCodes.random_erasure_threshold
