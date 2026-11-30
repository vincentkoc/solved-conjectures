import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-! Counting nodes in an open centered grid arc and comparing torus radial distances. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real
open scoped Classical
noncomputable section

def gridNodes (N C : ℕ) := (range N).filter fun a => min a (N-a)<C

theorem grid_nodes_upper (N C : ℕ) : (gridNodes N C).card≤2*C := by
  have sub : gridNodes N C⊆range C ∪ Ico (N-C) N := by
    intro a ha
    obtain ⟨ar,near⟩ := mem_filter.mp ha
    have bound := mem_range.mp ar
    rcases lt_or_ge a C with low|high
    · exact mem_union_left _ (mem_range.mpr low)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,bound⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range,Nat.card_Ico] at h
  omega

theorem grid_nodes_lower {N C : ℕ} (fit : 2*C≤N) : 2*C≤(gridNodes N C).card+1 := by
  let U := range C
  let V := Ico (N+1-C) N
  have sub : U∪V⊆gridNodes N C := by
    intro a ha
    rcases mem_union.mp ha with u|v
    · have high := mem_range.mp u
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(min_le_left _ _).trans_lt high⟩
    · obtain ⟨lo,hi⟩ := mem_Ico.mp v
      exact mem_filter.mpr ⟨mem_range.mpr hi,(min_le_right _ _).trans_lt (by omega)⟩
  have dis : Disjoint U V := disjoint_left.mpr fun a hu hv => by
    have u := mem_range.mp hu
    have v := (mem_Ico.mp hv).1
    omega
  have count := card_le_card sub
  rw [card_union_of_disjoint dis] at count
  simp only [U,V,card_range,Nat.card_Ico] at count
  omega

theorem radial_grid_gap {N a : ℕ} (ha : a<N) (x : ℝ) :
    abs (|x-round x| - (min a (N-a):ℕ)/(N:ℝ)) ≤
      |(x-(a:ℝ)/(N:ℝ))-round (x-(a:ℝ)/(N:ℝ))| := by
  have gap := abs_norm_sub_norm_le (x : AddCircle (1:ℝ)) (((a:ℝ)/(N:ℝ):ℝ) : AddCircle (1:ℝ))
  rw [←QuotientAddGroup.mk_sub,UnitAddCircle.norm_eq,UnitAddCircle.norm_eq,UnitAddCircle.norm_eq,
    abs_sub_round_div_natCast_eq,Nat.mod_eq_of_lt ha] at gap
  exact gap

#print axioms grid_nodes_upper
#print axioms grid_nodes_lower
#print axioms radial_grid_gap
end
end Arxiv.«2211.10788».PrimeRotation
