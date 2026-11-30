import Green39TwoThirdsExpansion
import Green39PrimeAffineThreshold
import Green39TypicalDifferenceSet

/-! # The two-test growth condition on the original adaptive Green 39 event -/

open Finset Real Filter Topology Green39IndependentSliceProbability Green39TwoThirdsExpansion
open Green39ThreeSetCoverCatalogue Green39PrimeAffineThreshold Green39AdaptiveAffineHoles
open Green39SharpAffineHoles Green39TypicalDifferenceSet
open scoped Classical Pointwise

namespace Green39ThreeSetSourceWitness

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def expands (d : ℝ) (k : ℕ) (T : Finset G) : Prop :=
  ∀ X Y : Finset G,k ≤ X.card → k ≤ Y.card → d*k*log k < (T+X+Y).card

def witness (d : ℝ) (k m : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G,T.card ≤ m ∧ A+T=univ ∧ expands d k T

omit [Fintype G] in
theorem signed {T : Finset G} {d : ℝ} {k : ℕ} (kt : k ≤ T.card) (all : expands d k T) :
    d*k*log k < (T+T+T).card ∧ d*k*log k < (T+T-T).card ∧ d*k*log k < (T-T-T).card := by
  have neg : k ≤ (-T).card := by simpa using kt
  exact ⟨all T T kt kt,by simpa only [sub_eq_add_neg] using all T (-T) kt neg,
    by simpa only [sub_eq_add_neg] using all (-T) (-T) neg neg⟩

theorem gap {p k m : ℕ} [NeZero p] (fit : k ≤ p) (d : ℝ) :
    0 ≤ (Green39.proportionCoverable p k m:ℝ)-chance (witness (G:=ZMod p) d k m) k ∧
    (Green39.proportionCoverable p k m:ℝ)-chance (witness (G:=ZMod p) d k m) k ≤
      chance (smallThree (G:=ZMod p) k ⌊d*k*log k⌋₊) k := by
  rw [source_proportion fit]
  let P := fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p),T.card ≤ m ∧ A+T=univ
  let Q := witness (G:=ZMod p) d k m
  let R := smallThree (G:=ZMod p) k ⌊d*k*log k⌋₊
  change 0 ≤ chance P k-chance Q k ∧ chance P k-chance Q k ≤ chance R k
  refine ⟨sub_nonneg.mpr (chance_mono k ?_),?_⟩
  · rintro A ⟨T,cap,cov,_⟩;exact ⟨T,cap,cov⟩
  · have sub : chance P k ≤ chance (fun A => Q A ∨ R A) k := chance_mono k (by
      rintro A ⟨T,cap,cov⟩
      by_cases bad : R A
      · exact Or.inr bad
      refine Or.inl ⟨T,cap,cov,?_⟩
      intro X Y xk yk
      apply Nat.lt_of_floor_lt
      by_contra! small
      exact bad ⟨T,X,Y,cov,xk,yk,small⟩)
    have h := sub.trans (chance_or k Q R)
    linarith only [h]

noncomputable def restricted (d : ℝ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (witness (G:=ZMod p.val) d p.val.sqrt (100*p.val.sqrt)) p.val.sqrt

theorem source_gap_limit {d : ℝ} (dp : 0<d) (upper : d<2/3) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)
      - restricted d p) atTop (𝓝 0) := by
  have top := sqrt_top.comp prime_order_top
  have inv : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (inv.comp top)
  · filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (gap (m:=100*p.val.sqrt) (Nat.sqrt_le_self _) d).1
  · filter_upwards [top.eventually (uniform_rate dp upper)] with p rate
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (gap (m:=100*p.val.sqrt) (Nat.sqrt_le_self _) d).2.trans (rate (ZMod p.val) (by simp))

theorem green39_iff {d : ℝ} (dp : 0<d) (upper : d<2/3) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ))
      atTop (𝓝 1) ↔ Tendsto (restricted d) atTop (𝓝 1) := by
  have delta := source_gap_limit dp upper
  constructor
  · intro h
    simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel] using h.sub delta
  · intro h
    simpa only [zero_add,Pi.add_apply,sub_add_cancel] using delta.add h

#print axioms signed
#print axioms gap
#print axioms source_gap_limit
#print axioms green39_iff

end Green39ThreeSetSourceWitness
