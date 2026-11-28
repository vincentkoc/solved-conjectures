import Erdos478SimultaneousSpacingCount

/-! # Separation of every pair of collisions at almost every prime -/
namespace Erdos478.PrimeSpacing
open Real Filter Topology Finset
open scoped Classical
noncomputable section

def Separated (c : ℝ) (p : ℕ) : Prop :=
  ∀ i j k l : ℕ, Collision p i k → Collision p j l → i≤j → (i,k)≠(j,l) →
    (p:ℝ)<(pairWeight k l (j-i):ℝ)*(log p)^c

theorem separated_iff {p : ℕ} (hp : p.Prime) (c : ℝ) : Separated c p ↔ ¬lightPair p (logCut c p) := by
  have logp := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have pos := Real.rpow_pos_of_pos logp c
  have cut : 0≤(p:ℝ)/(log p)^c := div_nonneg (Nat.cast_nonneg _) pos.le
  constructor
  · intro h
    rintro ⟨i,j,k,l,a,b,ij,ne,small⟩
    have ub := (Nat.le_floor_iff cut).mp small
    exact (not_le_of_gt (h i j k l a b ij ne)) ((le_div_iff₀ pos).mp ub)
  · intro no i j k l a b ij ne
    by_contra! le
    exact no ⟨i,j,k,l,a,b,ij,ne,Nat.le_floor ((le_div_iff₀ pos).mpr le)⟩

private theorem cost_ratio {X c : ℝ} (x : 1<X) :
    (8*X*(log X)^3/(log X/2)^c)/X=(8*(2:ℝ)^c)/(log X)^(c-3) := by
  have ll := Real.log_pos x
  rw [Real.div_rpow ll.le (by norm_num),Real.rpow_sub ll,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp [Real.rpow_pos_of_pos ll c |>.ne', (by linarith : X≠0),
    Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c |>.ne',ll.ne']

theorem joint_exceptional_zero {c : ℝ} (hc : 3<c) :
    Tendsto (fun X : ℕ => ((jointExceptional c X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have logGrow : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cost : Tendsto (fun X : ℕ => (8*(2:ℝ)^c)/(log X)^(c-3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0<c-3)).comp logGrow)
  apply density_zero_of_count (W:=fun X => 8*(X:ℝ)*(log X)^3/(log X/2)^c)
  · filter_upwards [eventually_ge_atTop 4,logGrow.eventually_ge_atTop 2] with X large enough
    exact joint_count_bound (by linarith) large enough
  · apply cost.congr'
    filter_upwards [eventually_ge_atTop 2] with X hx
    exact (cost_ratio (c:=c) (by exact_mod_cast hx : (1:ℝ)<X)).symm

def primeFraction (X : ℕ) (P : ℕ → Prop) : ℝ := (((Nat.primesLE X).filter P).card:ℝ)/X.primeCounting

theorem fraction_complement (P : ℕ → Prop) : ∀ᶠ X : ℕ in atTop,
    primeFraction X (fun p => ¬P p)=1-primeFraction X P := by
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
  have pos : (X.primeCounting:ℝ)≠0 := (Nat.cast_pos.mpr hx).ne'
  have all : primeFraction X P+primeFraction X (fun p => ¬P p)=1 := by
    rw [primeFraction,primeFraction,←add_div,←Nat.cast_add,card_filter_add_card_filter_not,
      Nat.primesLE_card_eq_primeCounting,div_self pos]
  linarith only [all]

/-- Outside a relative-density-zero set of rational primes, every two distinct
positive-index factorial collisions satisfy the weighted separation inequality. -/
theorem all_pairs_density_one {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (Separated c)) atTop (𝓝 1) := by
  have base := joint_exceptional_zero hc
  have complement := fraction_complement (fun p => lightPair p (logCut c p))
  apply (show Tendsto (fun X : ℕ => 1-((jointExceptional c X).card:ℝ)/X.primeCounting)
    atTop (𝓝 1) by simpa using tendsto_const_nhds.sub base).congr'
  filter_upwards [complement] with X hx
  change 1-primeFraction X (fun p => lightPair p (logCut c p))=_
  rw [←hx]
  unfold primeFraction
  congr 2
  apply congrArg Finset.card
  ext p
  simp only [mem_filter]
  exact and_congr_right fun hp => (separated_iff (Nat.mem_primesLE.mp hp).2 c).symm

#print axioms Separated
#print axioms separated_iff
#print axioms joint_exceptional_zero
#print axioms primeFraction
#print axioms fraction_complement
#print axioms all_pairs_density_one
end
end Erdos478.PrimeSpacing
