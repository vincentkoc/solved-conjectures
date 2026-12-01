import WilfSparseThresholdBand
import WilfSparseResidueCounts

/-! A residue count vector with bounded total gives an explicit numerical semigroup. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

abbrev Patterns (m s t : ℕ) := ↥((allowed m s).finsuppAntidiag t)

namespace Patterns

variable {m s t : ℕ} (v : Patterns m s t)

theorem sum_entries : ∑ i,v.val i=t := by
  have h := (mem_finsuppAntidiag'.mp v.property).1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

theorem le_total (i : Fin m) : v.val i ≤ t :=
  (single_le_sum (fun j _ => Nat.zero_le (v.val j)) (mem_univ i)).trans_eq (sum_entries v)

theorem zero_outside (i : Fin m) (h : i∉allowed m s) : v.val i=0 := by
  by_contra hn
  exact h ((mem_finsuppAntidiag'.mp v.property).2 (Finsupp.mem_support_iff.mpr hn))

def band (hm : 0 < m) {K : ℕ} (hk : 2*t+3 ≤ K) : Band m where
  pos := hm
  low := K-t
  high := K+1
  low_two := by omega
  separated := by omega
  height := fun i => if i.val=0 then 0 else ceiling K s i.val-v.val i
  at_zero := by intro i hi; simp [hi]
  bounds := by
    intro i hi
    simp only [if_neg hi,ceiling]
    have := le_total v i
    split <;> omega

theorem height_nonzero (hm : 0 < m) {K : ℕ} (hk : 2*t+3 ≤ K) (i : Fin m) (hi : i.val≠0) :
    (band v hm hk).height i=ceiling K s i.val-v.val i := by simp [band,hi]

theorem model_conductor {K : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    conductor (band v (hpos.trans hs) hk).semigroup=m*K+s+1 := by
  let b := band v (hpos.trans hs) hk
  change conductor b.semigroup=_
  have hupper (x : ℕ) (hx : m*K+s+1 ≤ x) : x∈b.semigroup := by
    let i := residue b.pos x
    have he : point m (x/m) i.val=x := split_point b.pos x
    rw [← he,b.point_mem]
    by_cases hi : i.val=0
    · rw [b.at_zero i hi]
      exact Nat.zero_le _
    · have hce : ceiling K s i.val ≤ x/m := by
        by_contra! hf
        have hlt := (point_below hs i _).mpr hf
        rw [he] at hlt
        omega
      exact (show b.height i ≤ ceiling K s i.val by rw [height_nonzero v _ hk i hi]; omega).trans hce
  have hlow : m*K+s∉b.semigroup := by
    let i : Fin m := ⟨s,hs⟩
    have hv : v.val i=0 := zero_outside v i (by simp [i,allowed])
    change point m K i.val∉b.semigroup
    rw [b.point_mem,height_nonzero v _ hk i (by exact Nat.ne_of_gt hpos),hv,Nat.sub_zero]
    simp [ceiling,i]
  apply le_antisymm
  · exact Nat.sInf_le (s:={c : ℕ | ∀ x,c ≤ x → x∈b.semigroup}) hupper
  · by_contra! h
    exact hlow (b.numerical.mem_of_conductor_le (Nat.le_of_lt_succ h))

theorem model_tally {K : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) (i : Fin m) :
    tally (band v (hpos.trans hs) hk).semigroup (hpos.trans hs) i=v.val i := by
  let b := band v (hpos.trans hs) hk
  change tally b.semigroup b.pos i=_
  by_cases hi : i.val=0
  · rw [tally_zero b.pos i hi,zero_outside v i (by simp [allowed,hi])]
  · rw [tally_at_nonzero b.numerical b.pos b.m_mem hs (model_conductor v hs hpos hk) i hi,
      b.level_eq,height_nonzero v _ hk i hi]
    have h := le_total v i
    unfold ceiling
    split <;> omega

theorem model_total {K : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    (off (band v (hpos.trans hs) hk).semigroup m).card=t := by
  rw [← tally_sum _ (hpos.trans hs)]
  simp_rw [model_tally v hs hpos hk]
  exact sum_entries v

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Patterns.model_conductor
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Patterns.model_tally

end Patterns
end WilfNumericalSemigroupConjecture.SparseDefect
