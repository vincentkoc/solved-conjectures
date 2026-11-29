import Green51HalfDensityEdgeCounts

/-! # Decomposing the failure count of a cube direction into its circuit cosets -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

noncomputable def sectionAt {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Finset (Cube n)) (y : Cube t) : Finset (Cube h) :=
  univ.filter fun x => e (y,x)∈A

theorem section_bit {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Finset (Cube n)) (y : Cube t) (x : Cube h) :
    bit (sectionAt e A y) x = bit A (e (y,x)) := by simp [bit,sectionAt]

theorem section_errors {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Finset (Cube n)) (b : Cube h) :
    ∑ y, (errors (sectionAt e A y) b 1).card=(errors A (e (0,b)) 1).card := by
  classical
  let I (x : Cube n) : ℕ := if bit A x+bit A (x+e (0,b))≠1 then 1 else 0
  have each (y : Cube t) (x : Cube h) : e (y,x+b)=e (y,x)+e (0,b) := by
    rw [←map_add];simp
  have row (y : Cube t) : (errors (sectionAt e A y) b 1).card=∑ x : Cube h, I (e (y,x)) := by
    simp [errors,card_filter,section_bit,I,each]
  simp_rw [row]
  calc
    _ = ∑ p : Cube t × Cube h, I (e p) := (Fintype.sum_prod_type _).symm
    _ = ∑ x : Cube n, I x := Equiv.sum_comp e.toEquiv I
    _ = _ := by simp [I,errors,card_filter]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.sectionAt
#print axioms Green51CircuitQuantization.section_bit
#print axioms Green51CircuitQuantization.section_errors
