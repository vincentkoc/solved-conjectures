import Green55SplitPhaseCharacters

/-! # The norm of the quadratic chirp in every dimension -/

open Finset Green55SplitPhaseCharacters
open scoped ComplexConjugate

namespace Green55QuadraticChirpMass

variable {p m : ℕ} [Fact p.Prime]

noncomputable def quadratic (x : V p m) : ZMod p := dotProduct x x / 2

theorem polar (h₂ : (2 : ZMod p) ≠ 0) (x y : V p m) :
    quadratic (x+y) = quadratic x + quadratic y + dotProduct x y := by
  unfold quadratic
  simp only [dotProduct_add,add_dotProduct]
  rw [dotProduct_comm y x]
  field_simp
  ring

noncomputable def chirp (x : V p m) : ℂ := ZMod.stdAddChar (quadratic x)

theorem shift (h₂ : (2 : ZMod p) ≠ 0) (x h : V p m) :
    chirp (x+h) * conj (chirp x) = chirp h * character h x := by
  have hn : chirp x * conj (chirp x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [chirp,AddChar.norm_apply]
  have ha : chirp (x+h) = chirp x * chirp h * character h x := by
    rw [symmetric h x]
    exact (show ZMod.stdAddChar (quadratic (x+h)) = _ by
      rw [polar h₂,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]; rfl)
  rw [ha]
  linear_combination (chirp h * character h x) * hn

theorem gauss (h₂ : (2 : ZMod p) ≠ 0) :
    ‖∑ x : V p m, chirp x‖^2 = Fintype.card (V p m) := by
  classical
  let S : ℂ := ∑ x : V p m, chirp x
  have hS : S * conj S = (Fintype.card (V p m) : ℂ) := by
    change (∑ y : V p m, chirp y) * conj (∑ x : V p m, chirp x) = _
    rw [map_sum,Finset.mul_sum]
    simp only [Finset.sum_mul]
    have hs (x : V p m) : (∑ y : V p m, chirp y * conj (chirp x)) = ∑ h : V p m, chirp h * character h x := by
      rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => chirp y * conj (chirp x))]
      exact sum_congr rfl (fun h _ => shift h₂ x h)
    simp_rw [hs]
    rw [sum_comm]
    simp only [← Finset.mul_sum,AddChar.sum_eq_ite,trivial_iff]
    simp [mul_ite,chirp,quadratic]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at hS
  exact_mod_cast hS

end Green55QuadraticChirpMass

#print axioms Green55QuadraticChirpMass.polar
#print axioms Green55QuadraticChirpMass.shift
#print axioms Green55QuadraticChirpMass.gauss
