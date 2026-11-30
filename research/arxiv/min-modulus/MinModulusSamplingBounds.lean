import MinModulusInvalidSetBound
import MinModulusDistinctSampling

/-! # Two-sided probability bounds for uniformly chosen sets of residues -/

open Finset
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def validFraction (n p : ℕ) [NeZero p] : ℝ :=
  ((validSets n p).card:ℝ)/(p.choose n:ℝ)

def scale (n : ℕ) := (2*n-1).choose n

theorem scales_compare {k : ℕ} (hk : 0<k) :
    scale (k+1) ≤ 3*((2*k).choose (k+1)) := by
  have eq := Nat.choose_mul_succ_eq (2*k) (k+1)
  rw [show 2*k+1-(k+1)=k by omega] at eq
  unfold scale
  rw [show 2*(k+1)-1=2*k+1 by omega]
  apply Nat.le_of_mul_le_mul_right (show (2*k+1).choose (k+1)*k ≤ (3*(2*k).choose (k+1))*k from ?_) hk
  nlinarith only [eq,Nat.mul_le_mul_left ((2*k).choose (k+1)) (show 2*k+1 ≤ 3*k by omega)]

theorem population_partition {n p : ℕ} [NeZero p] :
    (validSets n p).card+(invalidSets n p).card=p.choose n := by
  classical
  simpa [validSets,invalidSets,ZMod.card] using
    (card_filter_add_card_filter_not (s:=(univ : Finset (ZMod p)).powersetCard n) (p:=IsValidMod))

/-- If sampling without replacement costs at most a factor two, the relevant
scale is the number of all size-n multisets of n labels. -/
theorem sampling_bounds {n p : ℕ} [Fact p.Prime] (hn : 2≤n) (hs : n^2 ≤ p) :
    validFraction n p ≤ 6*p/(scale n:ℝ) ∧
    1-validFraction n p ≤ 2*((scale n:ℝ)-1)/p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have kpos : 0<k := by omega
  have hp : k+1<p := by nlinarith only [hs,show 1≤k by omega, Nat.zero_le (k*k)]
  let A : ℝ := (validSets (k+1) p).card
  let I : ℝ := (invalidSets (k+1) p).card
  let C : ℝ := p.choose (k+1)
  let F : ℝ := (k+1).factorial
  let M : ℝ := (2*k).choose (k+1)
  let B : ℝ := scale (k+1)
  have cp : 0<C := by dsimp [C]; exact_mod_cast Nat.choose_pos hp.le
  have fp : 0<F := by dsimp [F]; positivity
  have bpNat : 0<scale (k+1) := Nat.choose_pos (by omega : k+1 ≤ 2*(k+1)-1)
  have bp : 0<B := by dsimp [B];exact_mod_cast bpNat
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have v : A*F*M ≤ (p:ℝ)^k*p^2 := valid_set_bound hp kpos
  have norm : (p:ℝ)^(k+1) ≤ 2*(F*C) := label_normalizer (Fact.out : p.Prime).pos hp.le hs
  have vd := mul_le_mul_of_nonneg_left norm pp.le
  have comp : B ≤ 3*M := by dsimp [B,M]; exact_mod_cast scales_compare kpos
  have comp' := mul_le_mul_of_nonneg_left comp (show 0 ≤ A*F by dsimp [A,F]; positivity)
  have badNat := invalid_set_bound (p:=p) (show 0<k+1 by omega) hp
  have bad : (p:ℝ)*(I*F) ≤ (B-1)*(p:ℝ)^(k+1) := by
    dsimp [B,I,F]
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub bpNat]
    exact_mod_cast badNat
  have b1 : 1 ≤ B := by dsimp [B];exact_mod_cast bpNat
  have ib := mul_le_mul_of_nonneg_left norm (sub_nonneg.mpr b1)
  have total : A+I=C := by dsimp [A,I,C];exact_mod_cast (population_partition (n:=k+1) (p:=p))
  change A/C ≤ 6*p/B ∧ 1-A/C ≤ 2*(B-1)/p
  constructor
  · rw [div_le_div_iff₀ cp bp]
    apply le_of_mul_le_mul_left (a:=F) _ fp
    rw [pow_succ] at vd
    linarith only [comp',v,vd]
  · rw [one_sub_div cp.ne', div_le_div_iff₀ cp pp]
    apply le_of_mul_le_mul_left (a:=F) _ fp
    have eq : C-A=I := by linarith only [total]
    rw [eq]
    linarith only [bad,ib]

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.scales_compare
#print axioms Arxiv.«2607.08366».RandomValidity.population_partition
#print axioms Arxiv.«2607.08366».RandomValidity.sampling_bounds
