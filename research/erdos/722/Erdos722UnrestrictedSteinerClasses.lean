import Erdos722FullFillingAsymptotics
import Erdos722UnrestrictedPathIsomorphismCount

/-! # Rank, point symmetry and new classes on the pinned finite carrier -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem unmarked_members {d : ℕ} (hd : 3≤d) (c) (hc : c∈unmarkedClasses d hd) :
    ∃ D : Finset (Finset (Fin (4*2^d))), classOf D=c ∧ D.IsBlockDesign 3 4 ∧
      (binaryIncidence D).rank+(d+1)=4*2^d ∧ ∀ e : automorphisms D,e=1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨design,rank⟩ := design_rank d hd a
  obtain ⟨trivial,_⟩ := unmarked_properties ha
  exact ⟨_,rfl,design,rank,fun e => (Nat.card_eq_one_iff_unique.mp trivial).1.elim e 1⟩

theorem unmarked_nonempty (d : ℕ) (hd : 4≤d) : (unmarkedClasses d (by omega)).Nonempty := by
  apply card_pos.mp
  by_contra! h
  have zero : (unmarkedClasses d (by omega)).card=0 := by omega
  have le := (full_and_unmarked_range d hd).1
  rw [zero,zero_mul,Nat.cast_zero,zero_div] at le
  have lt : (1/2:ℝ)^d<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- The unmarked classes at every dimension shared with the two earlier families
are inhabited, disjoint from both, and have asymmetric representatives at the prescribed rank. -/
theorem additional_classes {d : ℕ} {hd : 6≤d} (L : Layout d hd) :
    let C := unmarkedClasses (d+2) (by omega)
    C.Nonempty ∧ Disjoint C (starClasses L ∪ latinClasses d hd) ∧
      ∀ c∈C, ∃ D : Finset (Finset (Fin (4*2^(d+2)))), classOf D=c ∧ D.IsBlockDesign 3 4 ∧
        (binaryIncidence D).rank+(d+3)=4*2^(d+2) ∧ ∀ e : automorphisms D,e=1 :=
  ⟨unmarked_nonempty _ (by omega),unmarked_classes_disjoint L,unmarked_members (by omega)⟩

#print axioms unmarked_nonempty
#print axioms unmarked_members
#print axioms additional_classes
end
end Erdos722.PathTransport
