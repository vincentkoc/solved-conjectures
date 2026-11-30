import Erdos722AffineQuarticLines
import Mathlib.FieldTheory.Finite.Basic

/-! The two primitive cube roots give the same affine four-point line. -/

namespace Erdos722.FoldedSystems
open Finset
variable {K : Type*} [Field K] [CharP K 2]

theorem cube_root_criteria (z : K) : z^2+z+1 = 0 ↔ z^3 = 1 ∧ z ≠ 1 := by
  constructor
  · intro h
    constructor
    · linear_combination (z-1)*h
    · rintro rfl
      rw [one_pow, CharTwo.add_self_eq_zero, zero_add] at h
      exact one_ne_zero h
  · rintro ⟨h,hn⟩
    have he : (z-1)*(z^2+z+1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

theorem two_cube_roots {z : K} (hz : z^2+z+1 = 0) (w : K) :
    w^2+w+1 = 0 ↔ w = z ∨ w = z+1 := by
  have he : w^2+w+1 = (w-z)*(w-(z+1)) := by
    linear_combination (w*z+w+1)*(CharP.cast_eq_zero K 2) - hz
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

variable [Fintype K] [DecidableEq K]

theorem cube_roots_iff : (∃ z : K, z^2+z+1 = 0) ↔ 3 ∣ Fintype.card K - 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← Fintype.card_units]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hp,hn⟩ := (cube_root_criteria _).mp hz
    have h0 : z ≠ 0 := by rintro rfl; simp at hp
    let u : Kˣ := Units.mk0 z h0
    have hu : orderOf u = 3 := orderOf_eq_prime_iff.mpr
      ⟨Units.ext (by simpa [u] using hp), fun he ↦ hn (congrArg (fun v : Kˣ ↦ (v:K)) he)⟩
    rw [← hu]
    exact orderOf_dvd_card
  · intro h
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 h
    obtain ⟨hp,hn⟩ := orderOf_eq_prime_iff.mp hu
    refine ⟨(u:K),(cube_root_criteria _).mpr ⟨?_, fun he ↦ hn (Units.ext he)⟩⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg (fun v : Kˣ ↦ (v:K)) hp

omit [CharP K 2] [Fintype K] in
theorem cardinal_four_line {a u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (h₁ : z ≠ 1)
    (hm : 1+z ≠ 0) : (fourLine a u z).card = 4 := by
  have huv : u*z ≠ 0 := mul_ne_zero hu hz
  have hsum : u+u*z ≠ 0 := by rw [show u+u*z = u*(1+z) by ring]; exact mul_ne_zero hu hm
  have huv' : u ≠ u*z := fun he ↦ h₁ (mul_left_cancel₀ hu ((mul_one u).trans he)).symm
  have haa : a ≠ a+u+u*z := by rw [add_assoc]; exact fun he ↦ hsum (by simpa using he.symm)
  have hac : a+u*z ≠ a+u+u*z := fun he ↦ hu (by simpa using (add_right_cancel he).symm)
  simp [fourLine,hu,huv,haa,hac,huv']

/-- Divisibility by three is exactly the obstruction to a fivefold block. -/
theorem five_exists_iff : (∃ B : Finset K, B.card = 4 ∧ (labels B).card = 5) ↔
    3 ∣ Fintype.card K - 1 := by
  rw [← cube_roots_iff (K := K)]
  constructor
  · rintro ⟨B,hc,hf⟩
    obtain ⟨_,_,z,_,hz,_⟩ := (five_iff_line B hc).mp hf
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    have hh := (cube_root_criteria _).mp hz
    have h₀ : z ≠ 0 := by rintro rfl; simp at hz
    have hm : 1+z ≠ 0 := fun h ↦ hh.2 (CharTwo.add_eq_zero.mp h).symm
    have hc := cardinal_four_line (a := (0:K)) one_ne_zero h₀ hh.2 hm
    exact ⟨_,hc,(five_iff_line _ hc).mpr ⟨0,1,z,one_ne_zero,hz,rfl⟩⟩

#print axioms cube_roots_iff
#print axioms five_exists_iff
end Erdos722.FoldedSystems
