import Green39PowerMixedExpansion
import Green39ExpandingSourceWitness

/-! # Necessary expansion inside the existential quantifier of the pinned power-slice question -/

open Filter Topology Real Finset Green39PowerSliceSizes Green39SmallSumsetCoverTail Green39PrimeAffineThreshold
open Green39IndependentSliceProbability Green39AdaptiveAffineHoles Green39TypicalDifferenceSet Green39SharpAffineHoles
open scoped Pointwise Classical

namespace Green39PowerSourceTransfer

def strong {G : Type*} [Fintype G] [AddCommGroup G] (h m c : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card≤c ∧ A+T=univ ∧ ∀ S : Finset G, h≤S.card → m<(T+S).card

theorem gap {p k h m c : ℕ} [NeZero p] (fit : k≤p) :
    0 ≤ (Green39.proportionCoverable p k c:ℝ)-chance (strong (G:=ZMod p) h m c) k ∧
    (Green39.proportionCoverable p k c:ℝ)-chance (strong (G:=ZMod p) h m c) k ≤
      chance (smallMixedCover (G:=ZMod p) h m) k := by
  let P := fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card≤c ∧ A+T=univ
  let Q := strong (G:=ZMod p) h m c
  let R := smallMixedCover (G:=ZMod p) h m
  have eq : (Green39.proportionCoverable p k c:ℝ)=chance P k := by
    rw [source_proportion fit]
  rw [eq]
  refine ⟨sub_nonneg.mpr (chance_mono k (P:=Q) (Q:=P) (by rintro A ⟨T,tc,cover,_⟩;exact ⟨T,tc,by simpa only [eq_univ_iff_forall,Finset.mem_add] using cover⟩)),?_⟩
  have incl : chance P k ≤ chance (fun A => Q A ∨ R A) k := chance_mono k (by
    rintro A ⟨T,tc,cover⟩
    by_cases small : R A
    · exact Or.inr small
    apply Or.inl
    refine ⟨T,tc,?_,?_⟩
    · simpa only [eq_univ_iff_forall,Finset.mem_add] using cover
    · intro S hs
      by_contra! near
      exact small ⟨T,S,by simpa only [eq_univ_iff_forall,Finset.mem_add] using cover,hs,near⟩)
  have sum := incl.trans (chance_or k Q R)
  linarith only [sum]

noncomputable def original (θ C : ℝ) (p : Prime) : ℝ :=
  Green39.proportionCoverable p.val (count θ p.val) ⌊C*(p.val:ℝ)^(1-θ)⌋₊

noncomputable def restricted (θ C d : ℝ) (p : Prime) : ℝ :=
  let : Fact p.val.Prime := ⟨p.property⟩
  chance (strong (G:=ZMod p.val) (count (1-θ) p.val) (budget θ d p.val) ⌊C*(p.val:ℝ)^(1-θ)⌋₊) (count θ p.val)

theorem prime_gap {θ d R : ℝ} (tp : 1/3<θ) (half : θ≤1/2) (dp : 0<d) (cut : d<(3*θ-1)/2)
    (rp : 0<R) (C : ℝ) : ∀ᶠ p : Prime in atTop,
    0≤original θ C p-restricted θ C d p ∧ original θ C p-restricted θ C d p≤(p.val:ℝ)^(-R) := by
  filter_upwards [prime_order_top.eventually (Green39PowerMixedExpansion.failure tp half dp cut rp)] with p rate
  let : Fact p.val.Prime := ⟨p.property⟩
  have one : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have fit : count θ p.val ≤ p.val := by
    have bound := rpow_le_rpow_of_exponent_le one (by linarith : θ≤1)
    simpa only [count,rpow_one,Nat.floor_natCast] using Nat.floor_le_floor bound
  have g := gap (h:=count (1-θ) p.val) (m:=budget θ d p.val) (c:=⌊C*(p.val:ℝ)^(1-θ)⌋₊) fit
  exact ⟨g.1,g.2.trans (rate (ZMod p.val) (ZMod.card _))⟩

theorem slice_iff {θ d : ℝ} (tp : 1/3<θ) (half : θ≤1/2) (dp : 0<d)
    (cut : d<(3*θ-1)/2) (C : ℝ) :
    Tendsto (original θ C) atTop (𝓝 1) ↔ Tendsto (restricted θ C d) atTop (𝓝 1) := by
  have h := prime_gap tp half dp cut (by norm_num : (0:ℝ)<1) C
  have van : Tendsto (fun p : Prime => 1/(p.val:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp prime_order_top
  have small : Tendsto (original θ C-restricted θ C d) atTop (𝓝 0) := by
    apply squeeze_zero' (h.mono fun p hp => hp.1) _ van
    filter_upwards [h] with p hp
    simpa only [Pi.sub_apply,rpow_neg_one,one_div] using hp.2
  constructor
  · intro yes
    have diff := yes.sub small
    simpa only [Pi.sub_apply,sub_zero,sub_sub_cancel] using diff
  · intro yes
    have sum := small.add yes
    simpa only [Pi.sub_apply,zero_add,sub_add_cancel] using sum

theorem variant_iff :
    (∀ θ : ℝ, 0<θ → θ≤1/2 → ∃ C>1, Tendsto (original θ C) atTop (𝓝 1)) ↔
      (∀ θ : ℝ, 0<θ → θ≤1/2 → ∃ C>1,
        if 1/3<θ then ∀ d : ℝ, 0<d → d<(3*θ-1)/2 → Tendsto (restricted θ C d) atTop (𝓝 1)
        else Tendsto (original θ C) atTop (𝓝 1)) := by
  constructor
  · intro h θ tp half
    obtain ⟨C,cp,yes⟩ := h θ tp half
    refine ⟨C,cp,?_⟩
    split_ifs with high
    · exact fun _ dp cut => (slice_iff high half dp cut C).mp yes
    · exact yes
  · intro h θ tp half
    obtain ⟨C,cp,yes⟩ := h θ tp half
    refine ⟨C,cp,?_⟩
    split_ifs at yes with high
    · let d := (3*θ-1)/4
      have dp : 0<d := by dsimp [d];linarith
      have cut : d<(3*θ-1)/2 := by dsimp [d];linarith
      exact (slice_iff high half dp cut C).mpr (yes d dp cut)
    · exact yes

#print axioms gap
#print axioms prime_gap
#print axioms slice_iff
#print axioms variant_iff

end Green39PowerSourceTransfer
