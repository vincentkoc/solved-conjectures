import Erdos478RelativeThinningSandwich
import Erdos478CollisionScaleEnvelopes
import Erdos478SampleScaleLimits

open Finset Filter
open scoped Topology Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (V : ℕ → Finset α) (f : ℕ → α → β) (H : ℕ → ℕ)

local notation "N" => (fun n => Finset.card (V n))
local notation "I" => (fun n => Finset.image (f n) (V n))
local notation "b" => (fun n => excess (V n) (f n))
local notation "R" => (fun n => Real.sqrt (pairMass (I n) (b n)))

theorem fixed_envelopes {t l u : ℝ} (grow : Tendsto H atTop atTop)
    (fits : ∀ᶠ n in atTop, H n ≤ N n) (mass : ∀ᶠ n in atTop, 0 < pairMass (I n) (b n))
    (sparse : Tendsto (fraction N H) atTop (𝓝 0))
    (scale : Tendsto (fun n => R n * fraction N H n) atTop (𝓝 t))
    (lo : l < Real.exp (-(t^2)/2)) (hi : (1+t)*Real.exp (-t) < u) :
    ∀ᶠ n in atTop, l < survival (V n) (f n) (H n) ∧ survival (V n) (f n) (H n) < u := by
  obtain ⟨v,lv,vl⟩ := exists_between lo
  obtain ⟨w,uw,wu⟩ := exists_between hi
  have room := probe_room N H grow sparse
  have limits := probes_zero N H grow sparse
  have rates := probe_scales N H R grow scale
  have plus := bernoulli_envelopes I b _ t (room.mono fun _ h => h.2.2.2.1) mass limits.1 rates.1 vl uw
  have minus := bernoulli_envelopes I b _ t (room.mono fun _ h => h.2.2.2.2) mass limits.2 rates.2 vl uw
  have err := perturb_error H grow
  filter_upwards [fits,room,plus,minus,err.eventually_lt_const (sub_pos.mpr lv),
    err.eventually_lt_const (sub_pos.mpr wu)] with n ok hr upper lower e₁ e₂
  have q := relative_sandwich (V n) (f n) hr.1 ok hr.2.1 hr.2.2.1 hr.2.2.2.1.2
  change _ - _ ≤ _ ∧ _ ≤ _ + _ at q
  change v < bernoulliFree (I n) (b n) ((1+perturb (H n))*((H n : ℝ)/N n)) ∧ _ at upper
  change _ ∧ bernoulliFree (I n) (b n) ((1-perturb (H n))*((H n : ℝ)/N n)) < w at lower
  constructor <;> linarith [q.1,q.2,upper.1,lower.2]

theorem fixed_rayleigh {t : ℝ} (grow : Tendsto H atTop atTop) (fits : ∀ᶠ n in atTop, H n ≤ N n)
    (sparse : Tendsto (fraction N H) atTop (𝓝 0))
    (scale : Tendsto (fun n => R n * fraction N H n) atTop (𝓝 t))
    (A : ℕ → ℝ) (cap : ∀ᶠ n in atTop, 0 < A n ∧ ∀ i ∈ I n, (b n i : ℝ) ≤ A n)
    (diffuse : Tendsto (fun n => A n * fraction N H n) atTop (𝓝 0)) :
    Tendsto (fun n => survival (V n) (f n) (H n)) atTop (𝓝 (Real.exp (-(t^2)/2))) := by
  have room := probe_room N H grow sparse
  have limits := probes_zero N H grow sparse
  have rates := probe_scales N H R grow scale
  have caps := probe_scales N H A grow diffuse
  have plus := rayleigh_of_diffuse I b _ A t (room.mono fun _ h => h.2.2.2.1) cap limits.1 caps.1 rates.1
  have minus := rayleigh_of_diffuse I b _ A t (room.mono fun _ h => h.2.2.2.2) cap limits.2 caps.2 rates.2
  have err := perturb_error H grow
  have below := plus.sub err
  have above := minus.add err
  rw [sub_zero] at below
  rw [add_zero] at above
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' below above
  · filter_upwards [fits,room] with n ok h using (relative_sandwich (V n) (f n) h.1 ok h.2.1 h.2.2.1 h.2.2.2.1.2).1
  · filter_upwards [fits,room] with n ok h using (relative_sandwich (V n) (f n) h.1 ok h.2.1 h.2.2.1 h.2.2.2.1.2).2

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.fixed_envelopes
#print axioms Erdos478.FiberLogSurvival.fixed_rayleigh
