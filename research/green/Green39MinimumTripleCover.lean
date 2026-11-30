import Green39UnrestrictedTripleGrowth
import Green39CyclicTripleUpper
import Green39PrimeAffineThreshold

/-! # Minimum triple-set size among unrestricted translate covers -/

open Real Finset Filter Topology Green39UnrestrictedCoverBound Green39UnrestrictedTripleGrowth
open Green39CyclicGaps Green39CyclicTripleUpper Green39IndependentSliceProbability Green39SharpAffineHoles
open Green39PrimeAffineThreshold Green39TypicalDifferenceSet Green39AdaptiveAffineHoles
open scoped Classical Pointwise

namespace Green39MinimumTripleCover

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Least triple-set budget of a full translate cover, with zero for an infeasible sample. -/
noncomputable def minimum (A : Finset G) : ℕ :=
  if h : ∃ m, smallTripleCover m A then Nat.find h else 0

theorem minimum_bounds {l u : ℕ} (A : Finset G) (low : ¬smallTripleCover l A)
    (high : smallTripleCover u A) : l < minimum A ∧ minimum A ≤ u := by
  let h : ∃ m, smallTripleCover m A := ⟨u,high⟩
  rw [minimum,dif_pos h]
  refine ⟨?_,Nat.find_min' h high⟩
  by_contra! small
  obtain ⟨T,c,sz⟩ := Nat.find_spec h
  exact low ⟨T,c,sz.trans small⟩

def window {p : ℕ} [NeZero p] (d b : ℝ) (k : ℕ) (A : Finset (ZMod p)) : Prop :=
  ⌊d*k*log k⌋₊ < minimum A ∧ minimum A ≤ 3*Green39CyclicTripleUpper.length b k ∧
    A+interval p (Green39CyclicTripleUpper.length b k)=univ

private theorem of_cover [d : DecidableEq G] (A T : Finset G) {m : ℕ} (cover : A+T=univ)
    (sz : ((T+T)-T).card ≤ m) : smallTripleCover m A := by
  have same : d=Classical.decEq G := Subsingleton.elim _ _
  subst d
  exact ⟨T,cover,sz⟩

theorem failure_rate {d a b : ℝ} (dp : 0<d) (dq : d<1/4) (ap : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      chance (fun A : Finset (ZMod p) => ¬window d b k A) k ≤ 1/(k:ℝ)+exp (-(a-1)*log k) := by
  filter_upwards [lower_rate dp dq,upper_rate ap ab] with k lo hi
  intro p _ eq
  let m := Green39CyclicTripleUpper.length b k
  let l := ⌊d*k*log k⌋₊
  have sub := chance_mono k (P:=fun A : Finset (ZMod p) => ¬window d b k A)
    (Q:=fun A => smallTripleCover l A ∨ A+interval p m≠univ) (by
      intro A h
      by_cases bad : smallTripleCover l A
      · exact Or.inl bad
      apply Or.inr
      intro cover
      have high := of_cover A (interval p m) cover (triple_card m)
      have bounds := minimum_bounds A bad high
      exact h ⟨bounds.1,bounds.2,cover⟩)
  have hlo := lo (ZMod p) (by rw [ZMod.card];exact eq)
  have hhi := hi p eq
  have hor := chance_or k (smallTripleCover (G:=ZMod p) l) (fun A => A+interval p m≠univ)
  exact sub.trans (hor.trans (add_le_add hlo hhi))

theorem at_primes {d b : ℝ} (dp : 0<d) (dq : d<1/4) (bp : 1<b) :
    Tendsto (fun p : Prime => letI : Fact p.val.Prime := ⟨p.property⟩
      chance (window (p:=p.val) d b p.val.sqrt) p.val.sqrt) atTop (𝓝 1) := by
  let a := (1+b)/2
  have ap : 1<a := by dsimp [a];linarith
  have ab : a<b := by dsimp [a];linarith
  have top := sqrt_top.comp prime_order_top
  have logtop : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have expzero : Tendsto (fun k : ℕ => exp (-(a-1)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (logtop.const_mul_atTop_of_neg (by linarith only [ap]))
  have both := inv.add expzero
  rw [zero_add] at both
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [top.eventually (failure_rate dp dq ap ab),top.eventually (both.eventually_lt_const (sub_pos.mpr hc))] with p rate tiny
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have hr := rate p.val rfl
    have sum := complement_chance (G:=ZMod p.val) (k:=p.val.sqrt) (by simp [Nat.sqrt_le_self]) (window d b p.val.sqrt)
    dsimp only [Function.comp_apply,Pi.add_apply] at tiny hr
    linarith only [sum,hr,tiny]
  · intro c hc
    filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have sum := complement_chance (G:=ZMod p.val) (k:=p.val.sqrt) (by simp [Nat.sqrt_le_self]) (window d b p.val.sqrt)
    have nn : 0≤chance (fun A : Finset (ZMod p.val) => ¬window d b p.val.sqrt A) p.val.sqrt := by unfold chance;positivity
    linarith only [sum,nn,hc]

#print axioms minimum_bounds
#print axioms failure_rate
#print axioms at_primes

end Green39MinimumTripleCover
