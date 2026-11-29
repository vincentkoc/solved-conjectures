import Green51AllPartitionDirections
import Green51PartitionErasureMargins
import Green51GuaranteedPopularity

/-! # Linear hyperplanes before and after balanced sampling -/

open scoped Pointwise

open Finset Module Green50Downsets Green51PopularLayers Green51UnevenAddresses Green51SparseReliability
open Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51PartitionConcentration

def linear_safe {n L : ℕ} (C : Fin L → Finset (Cube n)) (t : ℕ) : Prop :=
  ∃ H : Submodule (ZMod 2) (Cube n),n ≤ finrank (ZMod 2) H+1 ∧
    ∀ i,survives (C i) (H:Set (Cube n)).toFinset t

theorem linear_nonzero {n : ℕ} (hn : 2 ≤ n) (H : Submodule (ZMod 2) (Cube n))
    (dim : n ≤ finrank (ZMod 2) H+1) : ∃ z∈(H:Set (Cube n)).toFinset,z≠0 := by
  have hr : 0 < finrank (ZMod 2) H := by omega
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hr
  exact ⟨x,Set.mem_toFinset.mpr x.property,fun eq => hx (Subtype.ext eq)⟩

theorem linear_safe_of_close {n L : ℕ} (hn : 2 ≤ n) (lp : 0 < L) (t : ℕ) (A : Finset (Cube n))
    (dense : 2^n ≤ 2*A.card) (C : Fin L → Finset (Cube n)) {err : ℝ}
    (close : ¬has_error A C err) (margin : 2*(t:ℝ)*(L:ℝ)^2+err ≤ value n 1) :
    linear_safe C t := by
  obtain ⟨H,dim,rich⟩ := at_value n 1 A dense
  refine ⟨H,dim,?_⟩
  intro i
  apply (target_survival_iff _ _ _ (linear_nonzero hn H dim)).mpr
  intro z hz nz
  have h : |(L:ℝ)^2*((representatives (C i) z).card:ℝ)-(representatives A z).card| < err :=
    lt_of_not_ge (fun h => close ⟨i,z,nz,h⟩)
  have low := (abs_lt.mp h).1
  have high : (value n 1:ℝ) ≤ (representatives A z).card := by exact_mod_cast (rich z (Set.mem_toFinset.mp hz))
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  have cap : (2*(t:ℝ))*(L:ℝ)^2 < ((representatives (C i) z).card:ℝ)*(L:ℝ)^2 := by linarith
  exact_mod_cast (lt_of_mul_lt_mul_right cap (sq_nonneg _))

theorem linear_safe_transfers {n L : ℕ} (hn : 2 ≤ n) (lp : 0 < L) (A : Finset (Cube n))
    (C : Fin L → Finset (Cube n)) {t m : ℕ} {err : ℝ}
    (safe : linear_safe C t) (close : ¬has_error A C err)
    (margin : (m:ℝ) ≤ (2*(t:ℝ)+1)*(L:ℝ)^2-err) :
    ∃ H : Submodule (ZMod 2) (Cube n),n ≤ finrank (ZMod 2) H+1 ∧
      ∀ z∈H,m ≤ (representatives A z).card := by
  obtain ⟨H,dim,each⟩ := safe
  let i : Fin L := ⟨0,lp⟩
  have estimate := necessary_target_margin A (H:Set (Cube n)).toFinset C i
    (fun z nz => (lt_of_not_ge (fun bad => close ⟨i,z,nz,bad⟩)).le) (each i)
  have off (z : Cube n) (hz : z∈H) (nz : z≠0) : m ≤ (representatives A z).card := by
    exact_mod_cast margin.trans (estimate z (Set.mem_toFinset.mpr hz) nz)
  refine ⟨H,dim,fun z hz => ?_⟩
  by_cases zero : z=0
  · obtain ⟨u,hu,nu⟩ := linear_nonzero hn H dim
    have cap := (off u (Set.mem_toFinset.mp hu) nu).trans (card_filter_le ..)
    simpa [zero,representatives] using cap
  · exact off z hz zero

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.linear_safe
#print axioms Green51PartitionConcentration.linear_nonzero
#print axioms Green51PartitionConcentration.linear_safe_of_close
#print axioms Green51PartitionConcentration.linear_safe_transfers
