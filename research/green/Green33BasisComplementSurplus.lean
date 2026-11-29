import Green33MixedTranslateCounts
import Green33ReflectionRigidity

/-! A basis and a complementary translate cover cannot both have small
absolute excess unless the complement is small. -/
namespace Green33MixedKernel
open Finset Green33Multiplicity Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem mix_self (B : Finset G) (s : G) : mix B B s = reps B s := by
  rw [←card_reflectedPart]
  simp only [mix,reflectedPart,←card_filter]

theorem complement_product_bound (B C : Finset G) (basis : B+B=univ) (cover : B+C=univ) :
    ((B.card:ℝ)-1)*(B.card-2:ℝ) ≤
      ((B.card:ℝ)+B.card*C.card-Fintype.card G-C.card)*
        ((B.card:ℝ)^2+B.card-2*Fintype.card G) := by
  let T := B.card+B.card*C.card+1-(C.card+Fintype.card G)
  have raw (s : G) := mixed_row_cap B C basis cover s
  have bound (s : G) : reps B s ≤ T := by
    have h := raw s
    rw [mix_self] at h
    dsimp only [T]
    omega
  have ready : C.card+Fintype.card G ≤ B.card+B.card*C.card+1 := by
    have h := raw 0
    omega
  have eq : (T:ℝ)-1=(B.card:ℝ)+B.card*C.card-Fintype.card G-C.card := by
    dsimp only [T]
    rw [Nat.cast_sub ready]
    push_cast
    ring
  simpa only [eq] using cap_surplus B basis T bound

theorem joint_surplus (B C : Finset G) (basis : B+B=univ) (cover : B+C=univ) :
    C.card ≤ (B.card^2-2*Fintype.card G) + (B.card*C.card-Fintype.card G) + 2 := by
  obtain ⟨s,reflection⟩ := exists_reflection B basis
  have sub : reflectedPart B s ⊆ B := filter_subset ..
  rw [card_sdiff_of_subset sub,card_reflectedPart] at reflection
  have cap := mixed_row_cap B C basis cover s
  rw [mix_self] at cap
  omega

theorem exact_tiling_gap (B C : Finset G) (basis : B+B=univ) (cover : B+C=univ)
    (tiling : B.card*C.card=Fintype.card G) (three : 3 ≤ C.card) :
    2*Fintype.card G+C.card ≤ B.card^2+2 := by
  have bound := joint_surplus B C basis cover
  omega

theorem small_basis_cover_cost (B C : Finset G) (basis : B+B=univ) (cover : B+C=univ)
    (small : B.card^2 ≤ 2*Fintype.card G) :
    Fintype.card G + C.card ≤ B.card*C.card + 2 := by
  have bound := joint_surplus B C basis cover
  have count := mixed_surplus B C cover
  omega

#print axioms mix_self
#print axioms complement_product_bound
#print axioms joint_surplus
#print axioms exact_tiling_gap
#print axioms small_basis_cover_cost
end Green33MixedKernel
