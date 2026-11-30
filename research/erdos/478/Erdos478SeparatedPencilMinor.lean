import Erdos478PrecedingEndpointFields
import Erdos478TriangularPencilRelation

/-! The two-row determinant is nonzero on every characteristic-zero tuple of
square-separated factorial-gap roots, for any two nonzero integer rows. -/
namespace Erdos478.QuadraticPencils
open Finset Polynomial LocalSpacing
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem separated_pencil_minor {s t : ℕ} (r k : Fin (s+t) → ℕ) (z : Fin (s+t) → K)
    (large : ∀ i,2<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (z i) (translatedGap ℚ (r i) (k i))=0)
    (a : Fin s → ℤ) (b : Fin t → ℤ) (na : a≠0) (nb : b≠0) :
    pencilMinor a b (fun i => z (i.castAdd t)) (fun j => z (j.natAdd s))≠0 := by
  let x := fun i : Fin s => z (i.castAdd t)
  let y := fun j : Fin t => z (j.natAdd s)
  let E := precedingField z
  have deg := preceding_degree r k z large sep roots
  have linear : moment 1 a x≠0 := by
    intro h
    apply na
    apply triangular_pencil_relation x (fun i => E (i.castAdd t))
      (fun i j h => mem_precedingField z (show i.castAdd t < j.castAdd t from h))
      (fun i => deg _) (a:=0) (b:=1) (fun i => ⟨(E _).zero_mem,(E _).one_mem⟩) (Or.inr one_ne_zero)
    simpa only [zero_mul,one_mul,zero_add,moment,pow_one] using h
  have xm (i : Fin s) (j : Fin t) : x i∈E (j.natAdd s) := by
    apply mem_precedingField
    change i.val<s+j.val
    omega
  have mm (d : ℕ) (j : Fin t) : moment d a x∈E (j.natAdd s) :=
    (E _).sum_mem fun i _ => (E _).mul_mem ((E _).intCast_mem _) (pow_mem (xm i j) d)
  intro van
  change pencilMinor a b x y=0 at van
  apply nb
  apply triangular_pencil_relation y (fun j => E (j.natAdd s))
    (fun i j h => mem_precedingField z (show i.natAdd s < j.natAdd s from Nat.add_lt_add_left h s))
    (fun j => deg _) (a:= -moment 1 a x) (b:=moment 2 a x)
    (fun j => ⟨(E _).neg_mem (mm 1 j),mm 2 j⟩) (Or.inl (neg_ne_zero.mpr linear))
  rw [pencil_sum]
  unfold pencilMinor at van
  linear_combination van

#print axioms separated_pencil_minor
end
end Erdos478.QuadraticPencils
