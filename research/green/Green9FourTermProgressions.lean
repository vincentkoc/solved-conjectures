import FormalConjectures.GreensOpenProblems.«9»
import Mathlib.Combinatorics.HalesJewett

/-! # Four distinct progression points in characteristic five -/

namespace Green9FourTermProgressions

abbrev Word (ι : Type*) := ι → ZMod 5

def term {ι : Type*} (a d : Word ι) (j : Fin 4) : Word ι := a + (j.val : ℕ) • d

theorem coeff_injective : Function.Injective (fun j : Fin 4 ↦ (j.val : ZMod 5)) := by decide

theorem term_injective {ι : Type*} {a d : Word ι} (hd : d ≠ 0) :
    Function.Injective (term a d) := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  intro j k e
  apply coeff_injective
  have h := congrFun e i
  change a i + j.val • d i = a i + k.val • d i at h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact mul_right_cancel₀ hi (by simpa only [nsmul_eq_mul] using add_left_cancel h)

theorem range_eq {ι : Type*} (a d : Word ι) :
    Set.range (term a d) = {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < 4)} := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, by exact_mod_cast j.isLt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by exact_mod_cast hj⟩, rfl⟩

theorem free_iff {ι : Type*} (S : Set (Word ι)) :
    S.IsAPOfLengthFree 4 ↔ ∀ a d : Word ι, d ≠ 0 → ¬∀ j, term a d j ∈ S := by
  constructor
  · intro h a d hd ht
    have he := ENat.card_congr (Equiv.ofInjective (term a d) (term_injective hd))
    have hc : ENat.card (Set.range (term a d)) = 4 := by
      simpa using he.symm
    have hl := h (Set.range (term a d)) (by rintro _ ⟨j, rfl⟩; exact ht j)
      ⟨a, d, hc, range_eq a d⟩
    norm_num at hl
  · rintro h T hT ⟨a, d, hc, he⟩
    rw [← range_eq] at he
    subst T
    by_cases hd : d = 0
    · subst d
      have he : term a 0 = fun _ ↦ a := by funext j; simp [term]
      rw [he, Set.range_const] at hc
      norm_num at hc
    · exact (h a d hd (fun j ↦ hT (Set.mem_range_self j))).elim

end Green9FourTermProgressions
