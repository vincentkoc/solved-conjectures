import Green51ExclusiveCoordinateBudget

/-! # The shared parity coordinates used by a block matching -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green53ParityThreshold
open scoped BigOperators
namespace Green51PrivateMatchingMixing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def out (Q : ι → Edge → Finset β) (M : ι → Finset Edge) :=
  bits (fun p : Row ι => Q p.1 p.2) (pack M)

theorem private_bit (Z : Finset β) (Q : ι → Edge → Finset β) (M : ι → Finset Edge)
    {b : ι} {z : β} (hz : z ∈ exclusive Z Q b) :
    z ∈ out Q M ↔ z ∈ bits (fun e => Q b e ∩ exclusive Z Q b) (M b) := by
  have global := bits_indicator (fun p : Row ι => Q p.1 p.2) (pack M) z
  have loc := bits_indicator (fun e => Q b e ∩ exclusive Z Q b) (M b) z
  simp only [pack,sum_sigma] at global
  simp only [mem_inter,hz,and_true] at loc
  let f (c : ι) := ∑ e ∈ M c, if z ∈ Q c e then (1:F) else 0
  have other (c : ι) (ne : c≠b) : f c=0 :=
    sum_eq_zero (fun e _ => if_neg ((mem_filter.mp hz).2.2 c ne e))
  have one : (∑ c,f c)=f b := sum_eq_single b (fun c _ ne => other c ne)
    (fun no => (no (mem_univ _)).elim)
  change (if z∈out Q M then (1:F) else 0) = ∑ c,f c at global
  change (if z∈bits _ _ then (1:F) else 0) = f b at loc
  rw [one,←loc] at global
  by_cases h : z∈out Q M <;> by_cases j : z∈bits (fun e => Q b e ∩ exclusive Z Q b) (M b) <;> simp_all

theorem shared_output_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (M : ι → Finset Edge) :
    (out Q M).card ≤ ((shared Z Q) ∩ out Q M).card+
      ∑ b,(bits (fun e => Q b e ∩ exclusive Z Q b) (M b)).card := by
  classical
  let A (b : ι) := bits (fun e => Q b e ∩ exclusive Z Q b) (M b)
  have incl : out Q M ⊆ ((shared Z Q) ∩ out Q M) ∪ univ.biUnion A := by
    intro z hit
    by_cases share : z∈shared Z Q
    · exact mem_union_left _ (mem_inter.mpr ⟨share,hit⟩)
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp (bits_subset _ _ hit)
    have own : z∈exclusive Z Q p.1 := mem_filter.mpr ⟨sub p.1 p.2 hp,⟨p.2,hp⟩,by
      intro c ne j hj
      exact share (mem_filter.mpr ⟨sub p.1 p.2 hp,p.1,c,ne.symm,⟨p.2,hp⟩,j,hj⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p.1,mem_univ _,(private_bit Z Q M own).mp hit⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.private_bit
#print axioms Green51PrivateMatchingMixing.shared_output_budget
