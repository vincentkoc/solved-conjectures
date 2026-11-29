import Erdos478SimultaneousWeightedWindows
import Erdos478CanonicalRationalWindowImages

/-! # Near-full joint factorial images on the canonical positive index set -/
namespace Erdos478.AnchorQuotients
open Finset Real Filter Topology
open scoped Classical
noncomputable section

/-- The selected and full images use exactly the pinned natural-number residue convention. -/
theorem canonical_weighted_family [Fact p.Prime] {a b g : ℝ} (good : Regular a b g p)
    {ℓ v : ℕ} (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p)) {h : ℕ}
    (le : h≤powerWindow b p) (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+h<p) :
    (S.card:ℝ)*(h+1)≤((indices S h).image (fun i => i.factorial%p)).card+(S.card:ℝ)^2+S.card*h/(p:ℝ)^g ∧
      ((indices S h).image (fun i => i.factorial%p))⊆(Ico 1 p).image (fun i => i.factorial%p) := by
  constructor
  · rw [canonical_image_eq,card_image_of_injective _ (ZMod.val_injective p)]
    exact regular_family good prime hv S (fun _ => 1) le (fun A m => ⟨(valid A m).1,(valid A m).2,one_ne_zero⟩)
  · exact image_subset_image (indices_sub_host fun A m => (valid A m).2)

def missingEnvelope (a b g : ℝ) (p : ℕ) : ℝ := (p:ℝ)^(2*a-b)+(p:ℝ)^(-g)

theorem envelope_decay {a b g : ℝ} (gap : 2*a<b) (precision_pos : 0<g) :
    Tendsto (missingEnvelope a b g) atTop (𝓝 0) := by
  have u := (tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have w := (tendsto_rpow_neg_atTop precision_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun p : ℕ => (p:ℝ)^(2*a-b)+(p:ℝ)^(-g)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_sub,add_zero] using u.add w

theorem relative_missing [hp : Fact p.Prime] {a b g : ℝ} (good : Regular a b g p)
    {ℓ v : ℕ} (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p))
    (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+powerWindow b p<p) :
    let h := powerWindow b p
    (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
      (S.card:ℝ)*(h+1)*missingEnvelope a b g p := by
  let h := powerWindow b p
  let M := (S.card:ℝ)
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp.out.pos
  have cnt := anchor_count S (fun A m => (valid A m).1)
  have q : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have upper : M≤(p:ℝ)^(2*a) := by
    rw [show 2*a=a*(2:ℝ) by ring,rpow_mul pos.le,rpow_two]
    exact (show M≤(powerWindow a p:ℝ)^2 by dsimp [M];exact_mod_cast cnt).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) q 2)
  have length : (p:ℝ)^b≤(h:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have slab : M≤((h:ℝ)+1)*(p:ℝ)^(2*a-b) :=
    upper.trans (by
      calc (p:ℝ)^(2*a)=(p:ℝ)^b*(p:ℝ)^(2*a-b) := by rw [←rpow_add pos];congr 1;ring
           _≤_ := mul_le_mul_of_nonneg_right length (rpow_nonneg pos.le _))
  have one := (canonical_weighted_family good prime hv S (le_refl h) valid).1
  change M*(h+1:ℝ)≤_+M^2+M*h/(p:ℝ)^g at one
  have aa := mul_le_mul_of_nonneg_left slab (show 0≤M by dsimp [M];positivity)
  have hh : M*h/(p:ℝ)^g≤M*((h:ℝ)+1)*(p:ℝ)^(-g) := by
    rw [rpow_neg pos.le,div_eq_mul_inv]
    gcongr
    linarith
  unfold missingEnvelope
  change M*(h+1:ℝ)-_≤M*(h+1:ℝ)*_
  linarith only [one,aa,hh]

/-- One set of ordinary relative density one works for every valuation class and
every finite anchor family chosen separately at each prime. -/
theorem density_one_joint_images {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : 0<g)
    (gap : 2*a<b) (exp : 4*a+3*b+2*g<1) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Regular a b g p)).card:ℝ)/X.primeCounting) atTop (𝓝 0) ∧
    Tendsto (missingEnvelope a b g) atTop (𝓝 0) ∧
    ∀ p : ℕ,∀ hp : p.Prime,letI : Fact p.Prime := ⟨hp⟩
      Regular a b g p → ∀ {ℓ v : ℕ},ℓ.Prime → 0<v → ∀ S : Finset (Anchor ℓ v p),
        (∀ A∈S,A.q≤powerWindow a p ∧ A.s+powerWindow b p<p) →
        let h := powerWindow b p
        (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
          (S.card:ℝ)*(h+1)*missingEnvelope a b g p := by
  refine ⟨by simpa only [exceptional_eq] using sparse_density ha hb hg.le exp,envelope_decay gap hg,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  exact fun good _ _ prime hv S valid => relative_missing good prime hv S valid

#print axioms canonical_weighted_family
#print axioms envelope_decay
#print axioms relative_missing
#print axioms density_one_joint_images
end
end Erdos478.AnchorQuotients
