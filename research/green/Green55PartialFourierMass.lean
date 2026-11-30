import Green55SplitPhaseCharacters
import Green55TriangleHilbertSchmidt

/-! # Parseval for the rearranged partial Fourier matrices -/

open Finset Green55SplitPhaseCharacters Green55TriangleHilbertSchmidt
open scoped ComplexConjugate

namespace Green55PartialFourierMass

variable {p m : ℕ} [NeZero p]

theorem inner_identity (a b : V p m → ℂ) :
    ∑ q, transform a q * conj (transform b q) =
      (Fintype.card (V p m) : ℂ) * ∑ t, a t * conj (b t) := by
  have ht (q : V p m) : transform a q * conj (transform b q) =
      ∑ s, conj (b s) * (transform a q * conj (character s q)) := by
    simp only [transform,map_sum,map_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    ring
  simp_rw [ht]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← Finset.mul_sum,inversion]
  ring

theorem parseval (a : V p m → ℂ) :
    ∑ q, ‖transform a q‖^2 = (Fintype.card (V p m) : ℝ) * ∑ t, ‖a t‖^2 := by
  have h := inner_identity a a
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

theorem array_mass (a : V p m → V p m → ℂ) (e : Equiv.Perm (V p m)) :
    squareMass (fun i k => transform (a (i-k)) (e i)) =
      Fintype.card (V p m) * squareMass a := by
  classical
  unfold squareMass
  have shift (i : V p m) : (∑ k, ‖transform (a (i-k)) (e i)‖^2) =
      ∑ v, ‖transform (a v) (e i)‖^2 :=
    (Equiv.subLeft i).sum_comp (fun v => ‖transform (a v) (e i)‖^2)
  simp_rw [shift]
  rw [sum_comm]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  exact (Equiv.sum_comp e (fun q => ‖transform (a v) q‖^2)).trans (parseval (a v))

end Green55PartialFourierMass

#print axioms Green55PartialFourierMass.inner_identity
#print axioms Green55PartialFourierMass.parseval
#print axioms Green55PartialFourierMass.array_mass
