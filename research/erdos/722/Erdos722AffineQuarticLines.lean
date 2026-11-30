import Erdos722FoldedQuartetMultiplicity

/-! The fivefold quartets are affine copies of the four-element field. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]

def fourLine (a u z : K) : Finset K := {a, a+u, a+u*z, a+u+u*z}

omit [DecidableEq K] in
/-- The elementary symmetric coefficients of a translated binary parallelogram. -/
theorem affine_coefficients (a u v : K) :
    firstCoeff a (a+u) (a+v) (a+u+v) = 0 ∧
    secondCoeff a (a+u) (a+v) (a+u+v) = u^2+u*v+v^2 := by
  have two : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor
  · unfold firstCoeff
    linear_combination (2*a+u+v)*two
  · unfold secondCoeff
    linear_combination (3*a^2+3*a*(u+v)+u*v)*two

omit [DecidableEq K] in
theorem affine_last (a b c d : K) : firstCoeff a b c d = 0 ↔ d = a+(b-a)+(c-a) := by
  have he : firstCoeff a b c d = d-(a+(b-a)+(c-a)) := by
    unfold firstCoeff
    linear_combination (b+c)*(CharP.cast_eq_zero K 2)
  rw [he, sub_eq_zero]

variable [Fintype K]

theorem five_iff_coefficients {a b c d : K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (labels {a,b,c,d}).card = 5 ↔ firstCoeff a b c d = 0 ∧ secondCoeff a b c d = 0 := by
  rw [exact_multiplicity hab hac had hbc hbd hcd]
  split_ifs <;> simp_all

omit [Field K] [CharP K 2] [Fintype K] in
private theorem distinct_quartet {a b c d : K} (hc : ({a,b,c,d} : Finset K).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [card_insert_eq_ite,card_singleton,mem_insert,mem_singleton] at hc
  split_ifs at hc <;> simp_all

/-- The root condition says that multiplication by z cycles the three nonzero directions. -/
theorem five_iff_line (B : Finset K) (hB : B.card = 4) :
    (labels B).card = 5 ↔ ∃ a u z : K, u ≠ 0 ∧ z^2+z+1 = 0 ∧ B = fourLine a u z := by
  constructor
  · intro hf
    obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hB
    obtain ⟨hf₁,hf₂⟩ := (five_iff_coefficients hab hac had hbc hbd hcd).mp hf
    let u := b-a
    let v := c-a
    let z := v/u
    have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
    have hub : a+u = b := by dsimp [u]; ring
    have hvc : a+v = c := by dsimp [v]; ring
    have hzd : a+u+v = d := ((affine_last _ _ _ _).mp hf₁).symm
    have hzu : u*z = v := by dsimp [z]; field_simp
    have he := (affine_coefficients a u v).2
    rw [hzd,hub,hvc,hf₂] at he
    refine ⟨a,u,z,hu,?_,?_⟩
    · apply (mul_eq_zero.mp (show u^2*(z^2+z+1) = 0 by
        calc
          _ = u^2+u*(u*z)+(u*z)^2 := by ring
          _ = 0 := by rw [hzu]; exact he.symm)).resolve_left (pow_ne_zero 2 hu)
    · unfold fourLine
      rw [hzu,hzd,hub,hvc]
  · rintro ⟨a,u,z,_,hz,rfl⟩
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := distinct_quartet hB
    apply (five_iff_coefficients hab hac had hbc hbd hcd).mpr
    refine ⟨(affine_coefficients a u (u*z)).1, ?_⟩
    rw [(affine_coefficients a u (u*z)).2]
    linear_combination u^2*hz

#print axioms affine_coefficients
#print axioms five_iff_line
end Erdos722.FoldedSystems
