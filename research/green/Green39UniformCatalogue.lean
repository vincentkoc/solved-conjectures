import Green39CatalogueTails

/-! # Uniform exponential deviation bound for any catalogue of sampled images -/

open Filter Topology Real Green39SampledCentreMeanLimit Green39CatalogueTails
open Green39IndependentSliceProbability Green39SampledHoleMeans
open scoped Classical

namespace Green39UniformCatalogue

theorem square_exponent {k c p ε : ℝ} (kpos : 0<k) (cpos : 0<c) (room : k^2 ≤ p) :
    -(ε*p/2)^2/(2*k*(2*c*k)^2) ≤ -(ε^2/(32*c^2))*k := by
  have hi : (k^2)^2 ≤ p^2 := by gcongr
  have large := mul_le_mul_of_nonneg_left hi (sq_nonneg ε)
  apply (div_le_iff₀ (by positivity : 0 < 2*k*(2*c*k)^2)).mpr
  calc
    -(ε*p/2)^2 ≤ -(ε^2*k^4/4) := by nlinarith only [large]
    _ = _ := by field_simp;ring

theorem deviation_rate {c : ℕ} (cp : 0<c) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], k^2 ≤ Fintype.card G →
    ∀ (ι : Type*) (I : Finset ι) (maps : ι → Fin c → G ≃ G),
      chance (fun A => ∃ i ∈ I, holes (maps i) A ≤ (exp (-(c:ℝ))-ε)*Fintype.card G) k ≤
        I.card * exp (-(ε^2/(32*c^2)) * k) := by
  filter_upwards [uniform_mean_floor c (half_pos he),eventually_ge_atTop (1:ℕ)] with k avg pos
  intro G _ _ order ι I maps
  have kpos : (0:ℝ)<k := by exact_mod_cast pos
  have cpos : (0:ℝ)<c := by exact_mod_cast cp
  have room : (k:ℝ)^2 ≤ Fintype.card G := by exact_mod_cast order
  have gp : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  let u := ε*Fintype.card G/2
  have base := adaptive_catalogue I maps (show k≤Fintype.card G by
    exact (Nat.le_self_pow (by decide : 2≠0) k).trans order) (show 0≤u by dsimp [u];positivity)
    (floor:=(exp (-(c:ℝ))-ε)*Fintype.card G) (by
      intro i _
      have h := (lt_div_iff₀ gp).mp (avg G order (maps i))
      dsimp [u]; linarith)
  apply base.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  exact square_exponent kpos cpos room

#print axioms square_exponent
#print axioms deviation_rate

end Green39UniformCatalogue
