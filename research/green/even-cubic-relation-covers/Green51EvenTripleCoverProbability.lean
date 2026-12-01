import Green51EvenTripleCoverRelations
import Green51BinaryTripleShearCount

/-! # exact fraction of labelled polynomial triples covering every nonvertical displacement -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def successfulTriples (z : Fin 3 → K) (e : ℕ) : Finset (Fin 3 → Kˣ×K) :=
  univ.filter (fun w => Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e)

theorem triple_count {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (z : Fin 3 → K) (e : ℕ) (room : 12+6*Nat.sqrt m ≤ m) :
    (successfulTriples z e).card = (Fintype.card K-1)*(Fintype.card K-2)*Fintype.card K^2 := by
  classical
  let P := fun w : Fin 3 → Kˣ×K => Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e
  let norm : (Fin 3 → Kˣ×K) ≃ (Fin 3 → Kˣ×K) := Equiv.piCongrRight fun _ => shearCoordinates
  have equiv : {w // P w} ≃ balancedThree K := norm.subtypeEquiv (fun w => by
    simpa [P,norm,shearCoordinates,Equiv.piCongrRight] using triple_coverage dim ev (fun i => ((w i).1:K)) (fun i => (w i).2) z
      (fun i => (w i).1.ne_zero) e room)
  have num := Fintype.card_congr equiv
  rw [balanced_count] at num
  rw [Fintype.card_subtype P] at num
  exact num

theorem triple_probability {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (z : Fin 3 → K) (e : ℕ) (room : 12+6*Nat.sqrt m ≤ m) :
    ((successfulTriples z e).card : ℚ)/Fintype.card (Fin 3 → Kˣ×K) =
      ((Fintype.card K : ℚ)-2)/((Fintype.card K : ℚ)*((Fintype.card K : ℚ)-1)^2) := by
  classical
  have size : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have qpos : 1 < (Fintype.card K : ℚ) := by exact_mod_cast size
  have qone : (Fintype.card K : ℚ)-1 ≠ 0 := by linarith
  have qnon : (Fintype.card K : ℚ) ≠ 0 := by linarith
  rw [triple_count dim ev z e room, Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_units]
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card K),Nat.cast_sub size]
  field_simp
  <;> ring

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.triple_count
#print axioms Green51EvenRelationCovers.triple_probability
