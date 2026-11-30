import Green39UnrestrictedSumsetGrowth
import Green39CyclicTripleUpper
import Green39PrimeAffineThreshold

/-! # Minimum expansion across all full covers and all test sets of size at least k -/

open Real Finset Filter Topology Green39SmallSumsetCoverTail Green39UnrestrictedSumsetGrowth
open Green39CyclicGaps Green39CyclicTripleUpper Green39IndependentSliceProbability Green39SharpAffineHoles
open Green39PrimeAffineThreshold Green39TypicalDifferenceSet Green39AdaptiveAffineHoles
open scoped Classical Pointwise

namespace Green39MinimumMixedCover

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Least mixed-sumset budget of a full translate cover, with zero for an infeasible sample. -/
noncomputable def minimum (k : ℕ) (A : Finset G) : ℕ :=
  if h : ∃ m, smallMixedCover k m A then Nat.find h else 0

theorem minimum_bounds {k l u : ℕ} (A : Finset G) (low : ¬smallMixedCover k l A)
    (high : smallMixedCover k u A) : l < minimum k A ∧ minimum k A ≤ u := by
  let h : ∃ m, smallMixedCover k m A := ⟨u,high⟩
  rw [minimum,dif_pos h]
  refine ⟨?_,Nat.find_min' h high⟩
  by_contra! small
  obtain ⟨T,S,c,ks,sz⟩ := Nat.find_spec h
  exact low ⟨T,S,c,ks,sz.trans small⟩

def window {p : ℕ} [NeZero p] (d b : ℝ) (k : ℕ) (A : Finset (ZMod p)) : Prop :=
  ⌊d*k*log k⌋₊ < minimum k A ∧ minimum k A ≤ Green39CyclicTripleUpper.length b k+k ∧
    A+interval p (Green39CyclicTripleUpper.length b k)=univ

private theorem of_cover [d : DecidableEq G] (A T S : Finset G) {k m : ℕ} (ks : k ≤ S.card) (cover : A+T=univ)
    (sz : (T+S).card ≤ m) : smallMixedCover k m A := by
  have same : d=Classical.decEq G := Subsingleton.elim _ _
  subst d
  exact ⟨T,S,cover,ks,sz⟩

private theorem interval_size {p : ℕ} [NeZero p] {k : ℕ} (fit : k≤p) : (interval p k).card=k := by
  unfold interval
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  have e := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le fit),ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le fit)] using e

private theorem interval_sum_card {p : ℕ} [NeZero p] (m k : ℕ) :
    (interval p m+interval p k).card ≤ m+k := by
  have sub : interval p m+interval p k ⊆ interval p (m+k) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    exact (mem_image (f:=fun t : ℕ => (t:ZMod p)) (s:=range (m+k))).mpr ⟨i+j,mem_range.mpr (by omega),Nat.cast_add ..⟩
  exact (card_le_card sub).trans ((card_image_le (s:=range (m+k)) (f:=fun t : ℕ => (t:ZMod p))).trans (card_range _).le)

theorem failure_rate {d a b : ℝ} (dp : 0<d) (dq : d<1/4) (ap : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      chance (fun A : Finset (ZMod p) => ¬window d b k A) k ≤ 2/(k:ℝ)+exp (-(a-1)*log k) := by
  filter_upwards [lower_rate dp dq,upper_rate ap ab] with k lo hi
  intro p _ eq
  let m := Green39CyclicTripleUpper.length b k
  let l := ⌊d*k*log k⌋₊
  have sub := chance_mono k (P:=fun A : Finset (ZMod p) => ¬window d b k A)
    (Q:=fun A => smallMixedCover k l A ∨ A+interval p m≠univ) (by
      intro A h
      by_cases bad : smallMixedCover k l A
      · exact Or.inl bad
      apply Or.inr
      intro cover
      have hs := interval_size (p:=p) (k:=k) (eq ▸ Nat.sqrt_le_self p)
      have high := of_cover A (interval p m) (interval p k) hs.ge cover (interval_sum_card m k)
      have bounds := minimum_bounds A bad high
      exact h ⟨bounds.1,bounds.2,cover⟩)
  have hlo := lo (ZMod p) (by rw [ZMod.card];exact eq)
  have hhi := hi p eq
  have hor := chance_or k (smallMixedCover (G:=ZMod p) k l) (fun A => A+interval p m≠univ)
  exact sub.trans (hor.trans (add_le_add hlo hhi))

theorem at_primes {d b : ℝ} (dp : 0<d) (dq : d<1/4) (bp : 1<b) :
    Tendsto (fun p : Prime => letI : Fact p.val.Prime := ⟨p.property⟩
      chance (window (p:=p.val) d b p.val.sqrt) p.val.sqrt) atTop (𝓝 1) := by
  let a := (1+b)/2
  have ap : 1<a := by dsimp [a];linarith
  have ab : a<b := by dsimp [a];linarith
  have top := sqrt_top.comp prime_order_top
  have logtop : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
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

end Green39MinimumMixedCover
