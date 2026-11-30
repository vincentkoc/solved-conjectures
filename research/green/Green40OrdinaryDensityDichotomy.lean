import Green40NaturalPeriodCounts
import Green40DensityBandFrequency

/-! # An ordinary limiting threshold frequency can only be zero or one -/

open Finset Filter Topology Green40 Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40HarmonicSupportingValues Green40CapacityThresholds Green40LogarithmicScale
  Green40DensityCutIntervals Green40NaturalPeriodCounts
open scoped Classical

namespace Green40OrdinaryDensityDichotomy

def below (R : ℕ) (x : ℝ) (n : ℕ) : Prop := (minDensity n R).toReal ≤ x

private theorem count_interval (P : ℕ → Prop) {a b : ℕ} (le : a≤b) :
    count P b-count P a = ((Ico a b).filter P).card := by
  unfold count
  rw [←Finset.sum_Ico_eq_sub _ le,←Finset.sum_filter]; simp

theorem cut_counts {R : ℕ} (hr : 0 < R) (x : ℝ) (d : ℕ) :
    count (below R x) (shortest R (d+1))-count (below R x) (shortest R d) =
      (clipped R d x : ℝ)-shortest R d ∧
    count (below R x) (shortest R (d+1))=count (below R x) (clipped R d x) := by
  let a := shortest R d
  let b := shortest R (d+1)
  let z := clipped R d x
  have ab : a≤b := shortest_mono hr (Nat.le_succ d)
  have az : a≤z := le_max_left ..
  have zb : z≤b := max_le ab (min_le_left ..)
  have filled : (Ico a b).filter (below R x)=Ico a z := filtered_window hr d x
  have empty : (Ico z b).filter (below R x)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨⟨lo,hi⟩,ok⟩ := (show (z≤n ∧ n<b) ∧ below R x n by simpa using hn)
    have mem : n∈(Ico a b).filter (below R x) := mem_filter.mpr ⟨mem_Ico.mpr ⟨az.trans lo,hi⟩,ok⟩
    rw [filled] at mem
    exact (mem_Ico.mp mem).2.not_ge lo
  constructor
  · rw [count_interval _ ab,filled,Nat.card_Ico,Nat.cast_sub az]
  · apply sub_eq_zero.mp
    rw [count_interval _ zb,empty];simp

private theorem scale_gap {R : ℕ} (hr : 0 < R) :
    ∃ j : Fin R, coefficient R j.val ≠ coefficient R (j.val+1) := by
  have up : Tendsto (fun k : ℕ => (shortest R (R+R*k) : ℝ)/2^k) atTop (𝓝 (coefficient R 0*2)) := by
    simpa only [start,Nat.mul_succ,Nat.add_comm R (R*_)] using next_scale hr
  have endval := tendsto_nhds_unique (normalized_tendsto hr R) up
  by_contra! h
  have sum := Finset.sum_range_sub (coefficient R) R
  have z : (∑ i ∈ range R, (coefficient R (i+1)-coefficient R i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact sub_eq_zero.mpr (h ⟨i,mem_range.mp hi⟩).symm
  rw [z,endval] at sum
  linarith [coefficient_pos hr 0]

private theorem scaled_count {P : ℕ → Prop} {p l : ℝ} {a : ℕ → ℕ}
    (lim : Tendsto (fun N : ℕ => count P N/N) atTop (𝓝 p)) (up : Tendsto a atTop atTop)
    (scale : Tendsto (fun k : ℕ => (a k : ℝ)/2^k) atTop (𝓝 l)) :
    Tendsto (fun k : ℕ => count P (a k)/2^k) atTop (𝓝 (p*l)) := by
  apply ((lim.comp up).mul scale).congr'
  filter_upwards [up.eventually_ge_atTop 1] with k hk
  change (count P (a k)/a k)*((a k : ℝ)/2^k)=_
  have nz : (a k : ℝ) ≠ 0 := by positivity
  field_simp

theorem zero_or_one {R : ℕ} (hr : 0 < R) (x p : ℝ)
    (lim : Tendsto (fun N : ℕ => count (below R x) N/N) atTop (𝓝 p)) : p=0 ∨ p=1 := by
  obtain ⟨r,gap⟩ := scale_gap hr
  let j := r.val
  let d := fun k => j+R*k
  let a := fun k => shortest R (d k)
  let b := fun k => shortest R (d k+1)
  let z := fun k => clipped R (d k) x
  let H := count (below R x)
  let A := coefficient R j
  let B := coefficient R (j+1)
  have dt : Tendsto d atTop atTop := class_index_tendsto hr j
  have au : Tendsto a atTop atTop := (shortest_unbounded hr).comp dt
  have bu : Tendsto b atTop atTop := (shortest_unbounded hr).comp ((tendsto_add_atTop_nat 1).comp dt)
  have zu : Tendsto z atTop atTop := tendsto_atTop_mono (fun _ => le_max_left ..) au
  have ascale : Tendsto (fun k : ℕ => (a k : ℝ)/2^k) atTop (𝓝 A) := normalized_tendsto hr j
  have bscale : Tendsto (fun k : ℕ => (b k : ℝ)/2^k) atTop (𝓝 B) := by
    apply (normalized_tendsto hr (j+1)).congr
    intro k
    change (shortest R (j+1+R*k) : ℝ)/2^k = (shortest R (j+R*k+1) : ℝ)/2^k
    rw [Nat.add_right_comm]
  have ca := scaled_count lim au ascale
  have cb := scaled_count lim bu bscale
  have zs : Tendsto (fun k : ℕ => (z k : ℝ)/2^k) atTop (𝓝 (p*B-p*A+A)) := by
    apply ((cb.sub ca).add ascale).congr
    intro k
    have eq := (cut_counts hr x (d k)).1
    change H (b k)-H (a k)=(z k : ℝ)-a k at eq
    change H (b k)/2^k-H (a k)/2^k+(a k : ℝ)/2^k = _
    rw [←sub_div,eq,sub_div,sub_add_cancel]
  have same : Tendsto (fun k : ℕ => H (z k)/2^k) atTop (𝓝 (p*B)) := by
    apply cb.congr
    intro k
    exact congrArg (fun w : ℝ => w/2^k) (cut_counts hr x (d k)).2
  have ident := tendsto_nhds_unique (scaled_count lim zu zs) same
  have fact : (p*(p-1))*(B-A)=0 := by linarith only [ident]
  rcases mul_eq_zero.mp fact with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · exact (gap (sub_eq_zero.mp h).symm).elim

#print axioms cut_counts
#print axioms zero_or_one
end Green40OrdinaryDensityDichotomy
