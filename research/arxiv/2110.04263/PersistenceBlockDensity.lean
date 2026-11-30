import PersistenceDecimalWordBlocks
import Mathlib.Analysis.SpecificLimits.Basic

/-! The uniform count after any positive number of complete blocks of original digits. -/
namespace Arxiv.«2110.04263».WordSieve
open Finset

def unmarkedCount (m : ℕ) := 8^(width m)-period m

theorem block_partition (m : ℕ) : unmarkedCount m + period m = 8^(width m) := by
  have h := (marked m).card_le_univ
  rw [marked_card,words_card] at h
  exact Nat.sub_add_cancel h

theorem complement_card (m : ℕ) : (marked m)ᶜ.card = unmarkedCount m := by
  rw [Finset.card_compl,words_card,marked_card]
  rfl

/-- A finite bound, uniform over every seed coprime to five, with n complete blocks and
r arbitrary remaining digits. The first term is the single-orbit bound and the second
counts words for which no block can be used. -/
theorem block_bound (m n r a : ℕ) (ha : Nat.Coprime 5 a) :
    period m*countWords (n*width m+r) a ≤
    badBound m*8^(n*width m+r)+period m*(unmarkedCount m)^n*8^r := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.zero_mul,zero_add,pow_zero,mul_one]
    exact (Nat.mul_le_mul_left _ (countWords_le _ _)).trans (Nat.le_add_left ..)
  | succ n ih =>
    let k := n*width m+r
    have size : (n+1)*width m+r=width m+k := by dsimp [k];ring
    rw [size,countWords_add,←(marked m).sum_add_sum_compl (fun w => countWords k (a*value w)),Nat.mul_add]
    have good := Nat.mul_le_mul_left (period m) (marked_tail m k a ha)
    have bad : period m*(∑ w ∈ (marked m)ᶜ,countWords k (a*value w)) ≤
        unmarkedCount m*(badBound m*8^k+period m*unmarkedCount m^n*8^r) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _w ∈ (marked m)ᶜ, (badBound m*8^k+period m*unmarkedCount m^n*8^r) :=
             sum_le_sum fun w _ => ih _ (ha.mul_right (value_coprime w))
           _ = _ := by simp only [sum_const,complement_card,smul_eq_mul]
    apply (Nat.add_le_add good bad).trans_eq
    rw [pow_add (8:ℕ) (width m) k,pow_succ (unmarkedCount m),←block_partition m]
    ring

#print axioms Arxiv.«2110.04263».WordSieve.block_partition
#print axioms Arxiv.«2110.04263».WordSieve.complement_card
#print axioms Arxiv.«2110.04263».WordSieve.block_bound
end Arxiv.«2110.04263».WordSieve

/-! Quantitative bounds on the fraction of surviving words, uniformly in a seed prime to five. -/
noncomputable section
namespace Arxiv.«2110.04263».WordSieve
open Filter

def missedFraction (m : ℕ) : ℝ := (unmarkedCount m:ℝ)/(8:ℝ)^(width m)
def orbitFraction (m : ℕ) : ℝ := (badBound m:ℝ)/(period m:ℝ)

theorem finite_fraction (m k a : ℕ) (ha : Nat.Coprime 5 a) :
    (countWords k a:ℝ)/8^k ≤ orbitFraction m+missedFraction m^(k/width m) := by
  let L := width m
  let n := k/L
  let r := k%L
  have split : n*L+r=k := by simpa [n,r,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div k L
  have raw := block_bound m n r a ha
  change _*(countWords (n*L+r) a) ≤ _ at raw
  rw [split] at raw
  have h : (period m:ℝ)*(countWords k a:ℝ) ≤
      (badBound m:ℝ)*(8:ℝ)^k+(period m:ℝ)*(unmarkedCount m:ℝ)^n*(8:ℝ)^r := by
    exact_mod_cast raw
  have pp : (0:ℝ)<period m := by unfold period;positivity
  have fact : (8:ℝ)^k=((8:ℝ)^L)^n*8^r := by
    nth_rewrite 1 [←split]
    rw [pow_add,←pow_mul,Nat.mul_comm L n]
  change _ ≤ (badBound m:ℝ)/(period m:ℝ)+((unmarkedCount m:ℝ)/8^L)^n
  calc _ = ((period m:ℝ)*countWords k a)/((period m:ℝ)*8^k) := by field_simp
       _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
       _ = _ := by rw [fact,div_pow];field_simp

theorem orbitFraction_bound (m : ℕ) :
    orbitFraction m ≤ 5*(9/10:ℝ)^m+2*(9/25:ℝ)^m := by
  have den : (0:ℝ)<(5:ℝ)^(2*m) := by positivity
  have raw := (Nat.cast_div_le (α:=ℝ) (m:=10^(m+1)) (n:=2^(2*m+1)))
  push_cast at raw
  unfold orbitFraction badBound period
  push_cast
  calc _ ≤ (9:ℝ)^m*(10^(m+1)/2^(2*m+1)+2)/5^(2*m) := by gcongr
       _ = _ := by
         simp only [pow_succ,pow_mul,div_pow]
         norm_num
         field_simp
         ring_nf
         rw [Nat.mul_comm m 2,pow_mul,show (10:ℝ)^2=4*25 by norm_num,mul_pow]

theorem orbitFraction_small : Tendsto orbitFraction atTop (nhds 0) := by
  apply squeeze_zero (fun m => by unfold orbitFraction;positivity) orbitFraction_bound
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤9/10) (by norm_num)).const_mul 5
  have j := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤9/25) (by norm_num)).const_mul 2
  simpa using h.add j

theorem missedFraction_lt_one (m : ℕ) : 0 ≤ missedFraction m ∧ missedFraction m < 1 := by
  have pos : 0<period m := by unfold period;positivity
  have part := block_partition m
  have le : unmarkedCount m<8^(width m) := by omega
  unfold missedFraction
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast le

/-- The bound is uniform over the seed, even when the seed changes with the word length. -/
theorem word_fraction_zero (a : ℕ → ℕ) (cop : ∀ k,Nat.Coprime 5 (a k)) :
    Tendsto (fun k => (countWords k (a k):ℝ)/8^k) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun ε he => Eventually.of_forall (fun k => he.trans_le (by positivity)),?_⟩
  intro ε he
  obtain ⟨m,hm⟩ := (orbitFraction_small.eventually_lt_const (half_pos he)).exists
  have pw := tendsto_pow_atTop_nhds_zero_of_lt_one (missedFraction_lt_one m).1 (missedFraction_lt_one m).2
  have Lpos : 0<width m := by unfold width period;positivity
  have td : Tendsto (fun k : ℕ => k/width m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (n*width m)] with k hk
    exact (Nat.le_div_iff_mul_le Lpos).mpr hk
  filter_upwards [(pw.comp td).eventually_lt_const (half_pos he)] with k hk
  exact (finite_fraction m k (a k) (cop k)).trans_lt (by change _+_ < ε;change missedFraction m^(k/width m)<ε/2 at hk;linarith)

#print axioms Arxiv.«2110.04263».WordSieve.finite_fraction
#print axioms Arxiv.«2110.04263».WordSieve.orbitFraction_bound
#print axioms Arxiv.«2110.04263».WordSieve.orbitFraction_small
#print axioms Arxiv.«2110.04263».WordSieve.missedFraction_lt_one
#print axioms Arxiv.«2110.04263».WordSieve.word_fraction_zero
end Arxiv.«2110.04263».WordSieve
end
