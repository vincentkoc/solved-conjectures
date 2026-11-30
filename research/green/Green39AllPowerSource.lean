import Green39AllPowerExpansion
import Green39PowerSourceTransfer

/-! # Requiring all sparse power-slice witnesses in Green 39 to expand -/

open Filter Topology Real Finset Green39PowerSliceSizes Green39PrimeAffineThreshold
open Green39IndependentSliceProbability Green39AllPowerExpansion
open Green39PowerSourceTransfer (strong original gap)
open scoped Pointwise Classical

namespace Green39AllPowerSource

noncomputable def expanding (r : ℕ) (θ C d : ℝ) (p : Prime) : ℝ :=
  let : Fact p.val.Prime := ⟨p.property⟩
  chance (strong (G:=ZMod p.val) (count (1-θ) p.val) (cutoff r θ d p.val) ⌊C*(p.val:ℝ)^(1-θ)⌋₊) (count θ p.val)

theorem prime_gap {θ d R : ℝ} {r : ℕ} (tp : 0<θ) (half : θ≤1/2) (rp : 0<r)
    (dp : 0<d) (cut : d+(1-θ)/(r:ℝ)<θ) (power : 0<R) (C : ℝ) :
    ∀ᶠ p : Prime in atTop, 0≤original θ C p-expanding r θ C d p ∧
      original θ C p-expanding r θ C d p≤(p.val:ℝ)^(-R) := by
  filter_upwards [prime_order_top.eventually (failure tp half rp dp cut power)] with p rate
  let : Fact p.val.Prime := ⟨p.property⟩
  have one : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have fit : count θ p.val ≤ p.val := by
    have bound := rpow_le_rpow_of_exponent_le one (by linarith : θ≤1)
    simpa only [count,rpow_one,Nat.floor_natCast] using Nat.floor_le_floor bound
  have g := gap (h:=count (1-θ) p.val) (m:=cutoff r θ d p.val) (c:=⌊C*(p.val:ℝ)^(1-θ)⌋₊) fit
  exact ⟨g.1,g.2.trans (rate (ZMod p.val) (ZMod.card _))⟩

theorem slice_iff {θ d : ℝ} {r : ℕ} (tp : 0<θ) (half : θ≤1/2) (rp : 0<r)
    (dp : 0<d) (cut : d+(1-θ)/(r:ℝ)<θ) (C : ℝ) :
    Tendsto (original θ C) atTop (𝓝 1) ↔ Tendsto (expanding r θ C d) atTop (𝓝 1) := by
  have h := prime_gap tp half rp dp cut (by norm_num : (0:ℝ)<1) C
  have van : Tendsto (fun p : Prime => 1/(p.val:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp prime_order_top
  have small : Tendsto (original θ C-expanding r θ C d) atTop (𝓝 0) := by
    apply squeeze_zero' (h.mono fun p hp => hp.1) _ van
    filter_upwards [h] with p hp
    simpa only [Pi.sub_apply,rpow_neg_one,one_div] using hp.2
  constructor
  · intro yes
    simpa only [Pi.sub_apply,sub_zero,sub_sub_cancel] using yes.sub small
  · intro yes
    simpa only [Pi.sub_apply,zero_add,sub_add_cancel] using small.add yes

theorem variant_iff :
    (∀ θ : ℝ, 0<θ → θ≤1/2 → ∃ C>1, Tendsto (original θ C) atTop (𝓝 1)) ↔
    (∀ θ : ℝ, 0<θ → θ≤1/2 → ∃ C>1, ∀ r : ℕ, 0<r → ∀ d : ℝ,
      0<d → d+(1-θ)/(r:ℝ)<θ → Tendsto (expanding r θ C d) atTop (𝓝 1)) := by
  constructor
  · intro h θ tp half
    obtain ⟨C,cp,yes⟩ := h θ tp half
    exact ⟨C,cp,fun _ rp _ dp cut => (slice_iff tp half rp dp cut C).mp yes⟩
  · intro h θ tp half
    obtain ⟨C,cp,yes⟩ := h θ tp half
    obtain ⟨r,rp,d,dp,cut⟩ := parameters tp half
    exact ⟨C,cp,(slice_iff tp half rp dp cut C).mpr (yes r rp d dp cut)⟩

#print axioms prime_gap
#print axioms slice_iff
#print axioms variant_iff

end Green39AllPowerSource
