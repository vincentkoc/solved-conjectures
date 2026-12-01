import GilbreathPrimeIndexDensity
import FormalConjectures.ErdosProblems.«427»

/-! Prime strings obstruct binary automaticity in each interior Gilbreath column. -/
open Filter Finset AutomaticSequence
open scoped Topology
namespace Gilbreath.ColumnResidues

private theorem bit_zero {n : ℕ} (h : Nat.nth Nat.Prime (n+1)%4=1) : primeBits n=0 := by
  unfold primeBits
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr (by omega)

theorem long_zero_blocks (strings : Erdos427.ShiuTheorem) (j W : ℕ) :
    ∃ start, ∀ r < W, primeBits (start+r+j)=0 := by
  have inf := strings (W+1) 1 4 (by omega) (by decide) (by decide)
  obtain ⟨m,hm,gt⟩ := inf.exists_gt j
  refine ⟨m-(j+1),?_⟩
  intro r hr
  apply bit_zero
  have idx : m-(j+1)+r+j+1=m+r := by omega
  rw [idx]
  exact hm _ (mem_image.mpr ⟨m+r,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩)

theorem column_not_automatic (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (j : ℕ) : ¬IsAutomatic 2 (fun k => ((d k (j+1)/2 : ℕ) : ZMod 2)) := by
  intro a
  obtain ⟨W,hW⟩ := kernel_bounded_runs _ ((column_automatic_iff j).mp a)
    (by norm_num : (0 : ℝ) < 1/2) (tail_density density j)
  obtain ⟨s,hs⟩ := long_zero_blocks strings j W
  obtain ⟨r,hr,nz⟩ := hW s
  exact nz (hs r hr)

#print axioms Gilbreath.ColumnResidues.long_zero_blocks
#print axioms Gilbreath.ColumnResidues.column_not_automatic
end Gilbreath.ColumnResidues
