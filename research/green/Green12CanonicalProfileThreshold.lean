import Green12PuncturedStarCount

/-! # Support conditions giving the pinned density bound -/

namespace Green12CanonicalProfileThreshold

open Finset Green12CommonProfileMass Green12RootedStarEmbedding
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def Bound : Prop := ((A.card:ℝ)/Fintype.card G)^15*(Fintype.card G:ℝ)^10 ≤ ((tuples A).card:ℝ)

theorem integral_profile : Fintype.card G*A.card^17 ≤ (tuples A).card*(realized A).card^4 :=
  le_trans (Nat.le_add_right ..) (Green12PuncturedStarCount.profile A)

omit [Fintype G] in
theorem difference_support : (realized A).card ≤ (A-A).card^2 := by
  have sub : realized A ⊆ (A-A) ×ˢ (A-A) := by
    intro p hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨sub_mem_sub (t 1).property (t 0).property,
      sub_mem_sub (t 2).property (t 0).property⟩
  simpa [sq] using card_le_card sub

theorem of_profile (hyp : (realized A).card^2 ≤ (Fintype.card G)^3*A.card) : Bound A := by
  by_cases hz : A.card=0
  · simp [Bound,hz]
  let a := A.card
  let N := Fintype.card G
  let D := (realized A).card
  let T := (tuples A).card
  have hn : 0 < N := Fintype.card_pos
  have ha : 0 < a := Nat.pos_of_ne_zero hz
  have le : N*a^2*a^15 ≤ N*a^2*(N^5*T) := calc
    _ = N*a^17 := by ring
    _ ≤ T*D^4 := integral_profile A
    _ = T*(D^2)^2 := by ring
    _ ≤ T*(N^3*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyp 2)
    _ = _ := by ring
  have cn : a^15 ≤ N^5*T := Nat.le_of_mul_le_mul_left le (Nat.mul_pos hn (pow_pos ha _))
  have cr : (a:ℝ)^15 ≤ (N:ℝ)^5*(T:ℝ) := by exact_mod_cast cn
  have hr : (0:ℝ)<N := by exact_mod_cast hn
  change ((a:ℝ)/N)^15*(N:ℝ)^10 ≤ T
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hr 15)]
  calc
    _ ≤ ((N:ℝ)^5*T)*(N:ℝ)^10 := mul_le_mul_of_nonneg_right cr (by positivity)
    _ = _ := by ring

theorem of_difference (hyp : (A-A).card^4 ≤ (Fintype.card G)^3*A.card) : Bound A := by
  apply of_profile
  calc
    _ ≤ ((A-A).card^2)^2 := Nat.pow_le_pow_left (difference_support A) _
    _ = (A-A).card^4 := by ring
    _ ≤ _ := hyp

end Green12CanonicalProfileThreshold

#print axioms Green12CanonicalProfileThreshold.Bound
#print axioms Green12CanonicalProfileThreshold.integral_profile
#print axioms Green12CanonicalProfileThreshold.difference_support
#print axioms Green12CanonicalProfileThreshold.of_profile
#print axioms Green12CanonicalProfileThreshold.of_difference
