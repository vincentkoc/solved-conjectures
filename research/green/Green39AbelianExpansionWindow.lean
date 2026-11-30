import Green39AbelianCriticalBlocks
import Green39MinimumMixedCover

/-! # The critical minimum mixed sumset in all growing finite abelian groups -/

open Real Finset Filter Topology Green39MinimumMixedCover Green39SmallSumsetCoverTail
open Green39UnrestrictedSumsetGrowth Green39IndependentSliceProbability Green39AdaptiveAffineHoles
open Green39SharpAffineHoles Green39TypicalDifferenceSet Green39PrimeAffineThreshold
open scoped Classical Pointwise

namespace Green39AbelianExpansionWindow

variable {G : Type*} [Fintype G] [AddCommGroup G]

def inWindow (d b : ℝ) (k : ℕ) (A : Finset G) : Prop :=
  ⌊d*k*log k⌋₊ < minimum k A ∧ minimum k A ≤ ⌊b*k*log k⌋₊

theorem failure_rate {d a b : ℝ} (dp : 0<d) (dq : d<1/4) (ap : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      chance (fun A : Finset G => ¬inWindow d b k A) k ≤ 2/(k:ℝ)+4*exp (-(a-1)*log k) := by
  filter_upwards [lower_rate dp dq,Green39AbelianCriticalBlocks.upper_rate ap ab] with k lo hi
  intro G _ _ eq
  obtain ⟨T,U,ku,sz,miss⟩ := hi G eq
  let l := ⌊d*k*log k⌋₊
  have sub := chance_mono k (P:=fun A : Finset G => ¬inWindow d b k A)
    (Q:=fun A => smallMixedCover k l A ∨ A+T≠univ) (by
      intro A h
      by_cases bad : smallMixedCover k l A
      · exact Or.inl bad
      apply Or.inr
      intro cov
      exact h (minimum_bounds A bad ⟨T,U,cov,ku,sz⟩))
  exact sub.trans ((chance_or k _ _).trans (add_le_add (lo G eq) miss))

theorem growing_groups {ι : Type*} {F : Filter ι} (G : ι → Type*) [∀ i, Fintype (G i)]
    [∀ i, AddCommGroup (G i)] (grow : Tendsto (fun i => Fintype.card (G i)) F atTop)
    {d b : ℝ} (dp : 0<d) (dq : d<1/4) (bp : 1<b) :
    Tendsto (fun i => let k := (Fintype.card (G i)).sqrt
      chance (inWindow (G:=G i) d b k) k) F (𝓝 1) := by
  let a := (1+b)/2
  have ap : 1<a := by dsimp [a];linarith
  have ab : a<b := by dsimp [a];linarith
  have top := sqrt_top.comp grow
  have logtop : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have expzero : Tendsto (fun k : ℕ => exp (-(a-1)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (logtop.const_mul_atTop_of_neg (by linarith only [ap]))
  have both := inv.add (expzero.const_mul 4)
  rw [mul_zero,zero_add] at both
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [top.eventually (failure_rate dp dq ap ab),top.eventually (both.eventually_lt_const (sub_pos.mpr hc))] with i rate tiny
    let k := (Fintype.card (G i)).sqrt
    have hr := rate (G i) rfl
    have sum := complement_chance (G:=G i) (k:=k) (Nat.sqrt_le_self _) (inWindow d b k)
    dsimp only [Function.comp_apply,Pi.add_apply] at tiny hr
    change c < chance (inWindow (G:=G i) d b k) k
    change 2/(k:ℝ)+4*exp (-(a-1)*log k) < 1-c at tiny
    linarith only [sum,hr,tiny]
  · intro c hc
    filter_upwards with i
    let k := (Fintype.card (G i)).sqrt
    have sum := complement_chance (G:=G i) (k:=k) (Nat.sqrt_le_self _) (inWindow d b k)
    have nn : 0≤chance (fun A : Finset (G i) => ¬inWindow d b k A) k := by unfold chance;positivity
    change chance (inWindow (G:=G i) d b k) k < c
    linarith only [sum,nn,hc]

#print axioms failure_rate
#print axioms growing_groups

end Green39AbelianExpansionWindow
