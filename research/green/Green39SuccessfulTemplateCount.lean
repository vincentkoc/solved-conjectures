import Green39CyclicBoundaryCode
import Green39EffectiveTemplatePeriods
import Green39TripleCatalogue

/-! # A finite catalogue for prescribed prime templates attaining positive confidence -/

open Finset Filter Topology Real Green39TemplateLossProfile Green39CyclicBoundaryCode
open Green39EffectiveTemplatePeriods Green39IndependentSliceProbability Green39TripleCatalogue
open scoped Pointwise Classical

namespace Green39SuccessfulTemplateCount

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

/-- All templates of the exact stated cardinality which cover with the specified probability. -/
noncomputable def useful (p k m : ℕ) [NeZero p] (ρ : ℝ) : Finset (Finset (ZMod p)) :=
  ((univ : Finset (ZMod p)).powersetCard m).filter fun T => ρ≤chance (fun A => A+T=univ) k

theorem useful_iff {p k m : ℕ} [NeZero p] {ρ : ℝ} {T : Finset (ZMod p)} :
    T∈useful p k m ρ ↔ T.card=m ∧ ρ≤chance (fun A => A+T=univ) k := by simp [useful]

noncomputable def direction {p : ℕ} [NeZero p] (d : ZMod p) (L : ℕ) : Finset (Finset (ZMod p)) :=
  univ.filter fun T => (boundary T d).card ≤ L

theorem direction_bound {p : ℕ} [Fact p.Prime] {d : ZMod p} (nz : d≠0) (L : ℕ) :
    (direction d L).card ≤ 2*((L+1)*p^L) := by
  let W := (univ : Finset Bool) ×ˢ small (G:=ZMod p) L
  have sub : (direction d L).card ≤ W.card := by
    apply card_le_card_of_injOn (fun T => code T d)
    · intro T hT
      have cut : (boundary T d).card ≤ L := (mem_filter.mp hT).2
      exact mem_product.mpr ⟨mem_univ _,(Green39TripleCatalogue.small_iff _ _).mpr cut⟩
    · exact (injective nz).injOn
  have count := small_count (G:=ZMod p) L (by rw [ZMod.card];exact (Fact.out : p.Prime).pos)
  exact sub.trans (show W.card ≤ 2*((L+1)*p^L) by
    simpa only [W,card_product,card_univ,Fintype.card_bool,ZMod.card] using Nat.mul_le_mul_left 2 count)

theorem catalogue {p k m L : ℕ} [Fact p.Prime] {ρ : ℝ}
    (periods : ∀ T ∈ useful p k m ρ, 1 < (near T L).card) :
    (useful p k m ρ).card ≤ p*(2*((2*L+1)*p^(2*L))) := by
  let dirs := (univ : Finset (ZMod p)).erase 0
  have incl : useful p k m ρ ⊆ dirs.biUnion (fun d => direction d (2*L)) := by
    intro T hT
    obtain ⟨d,hd,nz⟩ := exists_mem_ne (periods T hT) 0
    apply mem_biUnion.mpr
    refine ⟨d, mem_erase.mpr ⟨nz, mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have h : defect T d<L := (mem_filter.mp hd).2
    rw [size];omega
  have bound : dirs.card ≤ p := by simpa [ZMod.card] using card_le_univ dirs
  calc
    _ ≤ _ := (card_le_card incl).trans (card_biUnion_le ..)
    _ ≤ ∑ _d∈dirs, 2*((2*L+1)*p^(2*L)) := sum_le_sum fun d hd =>
      direction_bound (mem_erase.mp hd).1 _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*((2*L+1)*p^(2*L))) bound

theorem typical_bound (c ρ : ℝ) (rp : 0<ρ) : ∃ D : ℕ, 0<D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k → ∀ m : ℕ, (m:ℝ) ≤ k*(log k+c) →
      (useful p k m ρ).card ≤ p*(2*((2*(D*k)+1)*p^(2*(D*k)))) := by
  obtain ⟨D,dp,large⟩ := many c ρ rp
  have hp : 0<ρ*exp (-c)/4 := by positivity
  have top := tendsto_natCast_atTop_atTop.const_mul_atTop hp
  refine ⟨D,dp,?_⟩
  filter_upwards [large,top.eventually_gt_atTop (1:ℝ)] with k high one
  intro p inst root m budget
  apply catalogue
  intro T hT
  obtain ⟨sz,win⟩ := useful_iff.mp hT
  have szr : (T.card:ℝ) ≤ k*(log k+c) := sz ▸ budget
  have bound := high p Fact.out root T szr win
  exact_mod_cast one.trans_le bound

#print axioms catalogue
#print axioms typical_bound

end Green39SuccessfulTemplateCount
