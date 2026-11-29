import ThetaResonanceScales

/-! A signed prefix can fall below a threshold only by accumulating endpoints below it. -/
namespace Arxiv.«2501.03234».ThetaNegativePrefixCount
open Finset Real ThetaCotangentTriangle ThetaShortReciprocalBlocks ThetaReciprocalCutoff
noncomputable section
open scoped Classical

def faults (g : ℕ → ℝ) (T : ℝ) (n : ℕ) :=
  ((range n).filter (fun j => (∑ i∈range (j+1),g i) < -T)).card

theorem lower (g : ℕ → ℝ) {T : ℝ} (hT : 0≤T) (hg : ∀ i, -1≤g i) (n : ℕ) :
    -(T+faults g T n) ≤ ∑ i∈range n,g i := by
  induction n with
  | zero => simpa [faults] using hT
  | succ n ih =>
    by_cases h : (∑ i∈range (n+1),g i) < -T
    · have hcount : faults g T (n+1)=faults g T n+1 := by
        unfold faults
        rw [range_add_one,filter_insert,if_pos h,card_insert_of_notMem]
        simp
      rw [hcount,Nat.cast_add,Nat.cast_one,sum_range_succ]
      linarith only [ih,hg n]
    · linarith only [le_of_not_gt h,Nat.cast_nonneg (α:=ℝ) (faults g T (n+1))]

theorem mono (g : ℕ → ℝ) (T : ℝ) : Monotone (faults g T) := by
  intro m n h
  exact card_le_card (filter_subset_filter _ (range_mono h))

def column (p J N k : ℕ) [Fact p.Prime] (T : ℝ) :=
  let a := max J (k+1)
  faults (fun i => sgn p (a+i) k) T (N-a)

theorem weighted_column {p J N k : ℕ} [Fact p.Prime] (hN : N≤p/2)
    {T : ℝ} (hT : 0≤T) :
    -(T+column p J N k T)*((p:ℝ)/(J+1)) ≤
      ∑ j∈Ico (max J (k+1)) N,w p j*sgn p j k := by
  let a := max J (k+1)
  let g := fun i => sgn p (a+i) k
  let D := T+column p J N k T
  have hD : 0≤D := add_nonneg hT (Nat.cast_nonneg _)
  by_cases ha : a<N
  · rw [sum_Ico_eq_sum_range]
    have hg (i : ℕ) : -1≤g i := by dsimp [g,sgn,quotientSign];split <;> norm_num
    have h := weighted_prefix_lower (fun i => w p (a+i)) g (n:=N-a) hD
      (by dsimp [w];apply (weight_pos (by omega) (by omega)).le)
      (by intro i hi;dsimp [w];apply (weight_pos (by omega) (by omega)).le)
      (by intro i hi;dsimp [w];apply weight_antitone <;> omega)
      (fun n hn => by
        change -(T+(faults g T (N-a):ℝ))≤_
        linarith only [lower g hT hg n,show (faults g T n:ℝ)≤faults g T (N-a) by exact_mod_cast mono g T hn])
    have hw : w p (a+0) ≤ (p:ℝ)/(J+1) := by
      simp only [Nat.add_zero,w]
      apply (weight_le (by omega) (by omega)).trans
      gcongr
      exact_mod_cast (show J+1≤2*a+1 by have := le_max_left J (k+1);dsimp [a];omega)
    exact (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr hD)).trans h
  · have hz : Ico (max J (k+1)) N=∅ := Ico_eq_empty (by dsimp [a] at ha;omega)
    rw [hz,sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (by positivity)

#print axioms lower
#print axioms weighted_column
end
end Arxiv.«2501.03234».ThetaNegativePrefixCount
