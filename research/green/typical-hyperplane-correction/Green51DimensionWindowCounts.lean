import Green51DimensionPhaseWindows

/-! # A finite upper bound for the number of exceptional dimensions -/

open scoped Pointwise

open Finset Green51UnevenAddresses
open scoped Classical
namespace Green51CorrectionDistribution

noncomputable def rare (X T : ℕ) := (Ico X (2*X)).filter
  (fun n => 2*(n+1-T)*value n 1≤2^n)

def phaseBand (T t b : ℕ) :=
  Icc (t+2^t/b-(20*(T-t)+2)) (t+2^t/b+(20*(T-t)+2))

def phaseCandidates (X T t : ℕ) :=
  (Icc 1 (4*2^t/X)).biUnion (phaseBand T t)

theorem candidate_count (X T t : ℕ) :
    X*(phaseCandidates X T t).card≤4*2^t*(40*(T-t)+5) := by
  let W := 40*(T-t)+5
  have band (b : ℕ) : (phaseBand T t b).card≤W := by
    rw [phaseBand,Nat.card_Icc]
    dsimp [W];omega
  have sum := sum_le_sum (s:=Icc 1 (4*2^t/X)) (fun b (_ : b∈Icc 1 (4*2^t/X)) => band b)
  have val : (∑ _b ∈ Icc 1 (4*2^t/X), W)=(4*2^t/X)*W := by simp [Nat.card_Icc]
  rw [val] at sum
  have c : (phaseCandidates X T t).card≤(4*2^t/X)*W := card_biUnion_le.trans sum
  have k := Nat.div_mul_le_self (4*2^t) X
  calc
    X*(phaseCandidates X T t).card≤X*((4*2^t/X)*W) := Nat.mul_le_mul_left _ c
    _=(4*2^t/X*X)*W := by ring
    _≤_ := Nat.mul_le_mul_right _ k

theorem powers_total (T : ℕ) : (∑ t ∈ range (T+1),2^t)+1=2^(T+1) := by
  induction T with
  | zero => decide
  | succ T ih =>
    rw [sum_range_succ,pow_succ (n:=T+1)]
    omega

theorem phase_weights (T : ℕ) :
    (∑ t ∈ range (T+1),2^t*(40*(T-t)+5))≤90*2^T := by
  induction T with
  | zero => decide
  | succ T ih =>
    rw [sum_range_succ]
    have eq : (∑ t ∈ range (T+1),2^t*(40*(T+1-t)+5))=
        (∑ t ∈ range (T+1),2^t*(40*(T-t)+5))+40*(∑ t ∈ range (T+1),2^t) := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have it := mem_range.mp hi
      rw [show T+1-i=T-i+1 by omega]
      ring
    rw [eq, Nat.sub_self]
    have p := powers_total T
    rw [pow_succ] at p
    rw [pow_succ]
    omega

theorem rare_upper {X T : ℕ} (reserve : 16*(T+1)≤X) :
    X*(rare X T).card≤360*2^T := by
  let J := range (T+1)
  have cover : rare X T⊆J.biUnion (phaseCandidates X T) := by
    intro n hn
    obtain ⟨int,bad⟩ := mem_filter.mp hn
    obtain ⟨t,b,lim,ib,close⟩ := dimension_window (mem_Ico.mp int).1 reserve bad
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),mem_biUnion.mpr ⟨b,ib,close⟩⟩
  have upper := (card_le_card cover).trans card_biUnion_le
  have lift := Nat.mul_le_mul_left X upper
  rw [mul_sum] at lift
  have cap := sum_le_sum (s:=J) (fun t (_ : t∈J) => candidate_count X T t)
  have eq : (∑ t ∈ J,4*2^t*(40*(T-t)+5))=4*(∑ t ∈ J,2^t*(40*(T-t)+5)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [eq] at cap
  have h := Nat.mul_le_mul_left 4 (phase_weights T)
  exact (lift.trans cap).trans (by dsimp only [J];omega)

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.rare
#print axioms Green51CorrectionDistribution.phaseBand
#print axioms Green51CorrectionDistribution.phaseCandidates
#print axioms Green51CorrectionDistribution.candidate_count
#print axioms Green51CorrectionDistribution.powers_total
#print axioms Green51CorrectionDistribution.phase_weights
#print axioms Green51CorrectionDistribution.rare_upper
