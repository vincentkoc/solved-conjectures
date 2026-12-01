import CunninghamJonesPaperUnitReduction
import CunninghamJonesOrdinaryUnitEquation

/-! A nonconstant proper factor gives a nontrivial ordinary S-unit quotient. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Finset NumberField
open scoped Polynomial Classical
noncomputable section

theorem unequal_nodes {A : ℤ[X]} {j : ℕ} (pos : 0<A.natDegree) (lt : A.natDegree<j) :
    ∃ i h : Node j,aeval (point i) A≠aeval (point h) A := by
  classical
  have hj : 0<j := by omega
  have non : Nonempty (Node j) := Fintype.card_pos_iff.mp (by rw [node_count hj];exact hj)
  let h := Classical.choice non
  by_contra! same
  let U:=A.map (Int.castRingHom (Tower j))
  have dU : U.natDegree=A.natDegree := natDegree_map_eq_of_injective (f:=Int.castRingHom (Tower j)) Int.cast_injective A
  have eq : U=C (aeval (point h) A) := by
    apply eq_of_degrees_lt_of_eval_index_eq (univ (α:=Node j)) (v:=@point j) (point_injective j).injOn
    · apply degree_le_natDegree.trans_lt
      exact_mod_cast (by simpa [dU,node_count hj] using lt : U.natDegree<(univ (α:=Node j)).card)
    · apply degree_le_natDegree.trans_lt
      exact_mod_cast (by simpa [node_count hj] using hj :
        (C (aeval (point h) A)).natDegree<(univ (α:=Node j)).card)
    · intro i _
      rw [eval_C]
      have fEq : algebraMap ℤ (Tower j)=Int.castRingHom (Tower j) := Subsingleton.elim ..
      exact (show U.eval (point i)=aeval (point i) A by simp [U,eval_map,aeval_def,fEq]).trans (same i h)
  have d:=congrArg natDegree eq
  rw [dU,natDegree_C] at d
  omega

theorem factor_quotient_unit {j t : ℕ} (hj : 0<j) (odd : Odd t) {A B : ℤ[X]}
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j) (i h : Node j) :
    ∃ nz : aeval (point i) A/aeval (point h) A≠0,
      Units.mk0 _ nz∈(finitePlaces (Tower j)).unit (Tower j) := by
  have a:=factor_unit hj odd (node_eq_int i) fac
  have b:=factor_unit hj odd (node_eq_int h) fac
  have na : aeval (point i) A≠0:=a.1
  have nb : aeval (point h) A≠0:=b.1
  refine ⟨div_ne_zero na nb,?_⟩
  convert ((finitePlaces (Tower j)).unit (Tower j)).div_mem (ordinary_unit _ a) (ordinary_unit _ b) using 1
  apply Units.ext
  rfl

#print axioms unequal_nodes
#print axioms factor_quotient_unit
end
end CunninghamChain.JonesUnitEquations
