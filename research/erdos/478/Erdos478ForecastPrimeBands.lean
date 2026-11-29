import Erdos478ForecastBandAbel

/-! # Two-sided reciprocal prime mass on every band above one lower cutoff -/

namespace Erdos478.CollisionPatterns
open Finset Filter Real Topology BandWeights
noncomputable section

/-- The same lower endpoint cutoff works for every width m. The error at
the lower endpoint tends to zero; its coefficient is the width e−d of the
chosen envelope for the prime counting function. -/
theorem prime_reciprocal_bands {P : ℕ → Prop} {c d e : ℝ} (input : countingInput P c)
    (hd : 0≤d) (dc : d<c) (ce : c<e) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      d*(log (log (4+k+m))-log (log (4+k)))-(e-d)/log (4+k) ≤
        harmonicMass P (k+m+3)-harmonicMass P (k+3) ∧
      harmonicMass P (k+m+3)-harmonicMass P (k+3) ≤
        e*(log (log (3+k+m))-log (log (3+k)))+(e-d)/log (4+k) := by
  let a := logEntry P
  let w (n : ℕ) := logWeight (4+n)
  have anti : Antitone w := fun i j h => logWeight_anti
    (by change 2≤4+(i:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) i])
    (by change 2≤4+(j:ℝ); linarith [Nat.cast_nonneg (α:=ℝ) j]) (by exact_mod_cast Nat.add_le_add_left h 4)
  have nn (n) : 0≤w n := inv_nonneg.mpr (mul_nonneg (by positivity)
    (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have lim := logEntry_limit input
  have env : ∀ᶠ n : ℕ in atTop, (n:ℝ)*d≤∑ i∈range n, a i ∧ (∑ i∈range n, a i)≤(n:ℝ)*e := by
    filter_upwards [lim.eventually_const_lt dc,lim.eventually_lt_const ce,eventually_gt_atTop 0] with n lo hi npos
    have pos : 0<(n:ℝ) := by exact_mod_cast npos
    exact ⟨by simpa only [mul_comm] using ((lt_div_iff₀ pos).mp lo).le,
      by simpa only [mul_comm] using ((div_lt_iff₀ pos).mp hi).le⟩
  obtain ⟨N,cut⟩ := eventually_atTop.mp env
  filter_upwards [eventually_ge_atTop N] with k hk
  intro m
  have lo := weighted_band (a:=a) (b:=fun _ => d) anti nn (k:=k)
    (fun j hj => by simpa using (cut j (hk.trans hj)).1) m
  have hi := weighted_band (a:=fun _ => e) (b:=a) anti nn (k:=k)
    (fun j hj => by simpa using (cut j (hk.trans hj)).2) m
  have ed : 0≤e-d := sub_nonneg.mpr (dc.trans ce).le
  have edge : ((k:ℝ)*(e-d))*w k≤(e-d)/log (4+k) := by
    calc
      _ = (e-d)*((k:ℝ)*w k) := by ring
      _ ≤ (e-d)*(1/log (4+k)) := mul_le_mul_of_nonneg_left (log_weight_boundary _) ed
      _ = _ := by ring
  have err₁ : ((∑ i∈range k, a i)-(k:ℝ)*d)*w k≤(e-d)/log (4+k) := by
    apply le_trans _ edge
    apply mul_le_mul_of_nonneg_right _ (nn k)
    linarith only [(cut k hk).2]
  have err₂ : ((k:ℝ)*e-(∑ i∈range k, a i))*w k≤(e-d)/log (4+k) := by
    apply le_trans _ edge
    apply mul_le_mul_of_nonneg_right _ (nn k)
    linarith only [(cut k hk).1]
  have band : (∑ i∈range m, a (k+i)*w (k+i))=harmonicMass P (k+m+3)-harmonicMass P (k+3) := by
    rw [← reciprocal_sum,← reciprocal_sum,sum_range_add]
    dsimp [a,w]
    ring
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum,band] at lo hi
  obtain ⟨lower,upper⟩ := band_weight_integral k m
  change _≤∑ i∈range m, w (k+i) at lower
  change (∑ i∈range m, w (k+i))≤_ at upper
  constructor
  · linarith only [lo,err₁,mul_le_mul_of_nonneg_left lower hd]
  · linarith only [hi,err₂,mul_le_mul_of_nonneg_left upper (hd.trans (dc.trans ce).le)]

#print axioms prime_reciprocal_bands
end
end Erdos478.CollisionPatterns
