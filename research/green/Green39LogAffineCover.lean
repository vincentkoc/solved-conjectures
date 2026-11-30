import Green39SmallBudgetTail
import Green39LogReflections
import Green39AffineCoverNumber
import Green39PrimeAffineThreshold

/-! # Logarithmic order of the number of affine images needed for full coverage -/

open Filter Topology Real Green39CountingAffineCovers Green39SmallBudgetTail Green39LogReflections
open Green39PrimeAffineThreshold Green39SharpAffineHoles Green39TypicalDifferenceSet
open Green39IndependentSliceProbability Green39AffineCoverNumber Green39AdaptiveAffineHoles
open scoped Classical

namespace Green39LogAffineCover

/-- The two integer bounds hold jointly. The upper budget is witnessed by reflected copies. -/
def bounded (p : ℕ) [NeZero p] (d b : ℝ) (A : Finset (ZMod p)) : Prop :=
  ⌊d*log p⌋₊ < number p A ∧ number p A ≤ ⌈b*log p⌉₊ ∧ reflectedFull p ⌈b*log p⌉₊ A

theorem finite_tails {d b η : ℝ} (dp : 0<d) (dq : d<1/4) (bp : 1<b) (hp : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      chance (fun A => ¬bounded p d b A) k < η := by
  have lim : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  filter_upwards [lower_rate dp dq,reflected_probability bp (half_pos hp),
    lim.eventually_lt_const (half_pos hp)] with k lower upper tiny
  intro p _ eq
  let l := ⌊d*log (p:ℝ)⌋₊
  let u := ⌈b*log (p:ℝ)⌉₊
  have sub := chance_mono k (P:=fun A => ¬bounded p d b A) (Q:=fun A =>
    complete p l A ∨ ¬reflectedFull p u A) (by
      intro A failure
      by_cases low : complete p l A
      · exact Or.inl low
      apply Or.inr
      intro high
      have existsBig : complete p u A := by
        obtain ⟨v,h⟩ := high
        exact ⟨Green39ReflectedCentres.shapes v,h⟩
      have h := bounds A low existsBig
      exact failure ⟨h.1,h.2,high⟩)
  apply sub.trans_lt ((chance_or k ..).trans_lt ?_)
  have lo : chance (complete p l) k < η/2 := (lower p eq).trans_lt tiny
  have hi : chance (fun A => ¬reflectedFull p u A) k < η/2 := upper p eq
  linarith only [lo,hi]

noncomputable def success (p : Prime) (d b : ℝ) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (bounded p.val d b) p.val.sqrt

theorem logarithmic_order {d b : ℝ} (dp : 0<d) (dq : d<1/4) (bp : 1<b) :
    Tendsto (fun p : Prime => success p d b) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro z hz
    have rate := (sqrt_top.comp prime_order_top).eventually (finite_tails dp dq bp (sub_pos.mpr hz))
    filter_upwards [rate] with p small
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have fit : p.val.sqrt ≤ Fintype.card (ZMod p.val) := by simp [Nat.sqrt_le_self]
    have sum := complement_chance fit (bounded p.val d b)
    have bound : chance (fun A => ¬bounded p.val d b A) p.val.sqrt < 1-z := small p.val rfl
    unfold success
    linarith only [bound,sum]
  · intro z hz
    filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have fit : p.val.sqrt ≤ Fintype.card (ZMod p.val) := by simp [Nat.sqrt_le_self]
    have sum := complement_chance fit (bounded p.val d b)
    have nonneg : 0 ≤ chance (fun A => ¬bounded p.val d b A) p.val.sqrt := by unfold chance;positivity
    unfold success
    linarith only [sum,nonneg,hz]

theorem unrestricted_bound {p k c : ℕ} [NeZero p] (fit : k≤p) :
    chance (complete p c) k ≤ (Green39.proportionCoverable p k (c*k):ℝ) := by
  apply le_trans _ (affine_cover_le_source fit)
  apply chance_mono
  rintro A ⟨s,h⟩
  refine ⟨s,?_⟩
  have cover := (zero_iff A s).mp h
  simp only [Finset.eq_univ_iff_forall,Finset.mem_add] at cover ⊢
  exact cover

#print axioms unrestricted_bound
#print axioms finite_tails
#print axioms logarithmic_order

end Green39LogAffineCover
