import Green51SparseDeletionCost
import Green51DestroyOneSum

/-! # Counting surviving representations across a target -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Green51DeletionPolicy
open scoped Classical Pointwise
namespace Green51SparseReliability

theorem total_representations {n : ℕ} (C : Finset (Cube n)) :
    ∑ z : Cube n,(representatives C z).card = C.card^2 := by
  classical
  have row (z : Cube n) : (representatives C z).card = ∑ x∈C,if z+x∈C then 1 else 0 := by
    simp [representatives]
  simp_rw [row]
  rw [sum_comm]
  have shift (x : Cube n) : (∑ z : Cube n,if z+x∈C then 1 else 0)=C.card := by
    have eq := Equiv.sum_comp (Equiv.addRight x) (fun v => if v∈C then (1:ℕ) else 0)
    calc _ = ∑ v : Cube n,if v∈C then (1:ℕ) else 0 := eq
         _ = _ := by simp
  simp [shift,pow_two]

theorem many_needed {n : ℕ} (C D : Finset (Cube n)) (t : ℕ) (stable : survives C D t)
    (nonzero : ∃ y∈D,y≠0) :
    (2*t+2)*D.card≤C.card^2 := by
  classical
  have off (z : Cube n) (hz : z∈D) (nz : z≠0) : 2*t+2≤(representatives C z).card := by
    have bound := (survive_nonzero C z nz t).mp (fun B sub cost => stable B sub cost hz)
    obtain ⟨m,eq⟩ := paired C z nz
    omega
  have lower (z : Cube n) (hz : z∈D) : 2*t+2≤(representatives C z).card := by
    by_cases zero : z=0
    · obtain ⟨y,hy,ny⟩ := nonzero
      have ge := (off y hy ny).trans (card_filter_le ..)
      simpa [zero,representatives] using ge
    · exact off z hz zero
  have tot := (sum_le_sum lower).trans (sum_le_univ_sum_of_nonneg (fun z => Nat.zero_le ((representatives C z).card)))
  simpa [total_representations,Nat.mul_comm] using tot

end Green51SparseReliability

#print axioms Green51SparseReliability.total_representations
#print axioms Green51SparseReliability.many_needed
