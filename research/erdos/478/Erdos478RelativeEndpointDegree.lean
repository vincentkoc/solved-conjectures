import Erdos478PolynomialEndpointSubfields
import Mathlib.RingTheory.AdjoinRoot

/-! A lower bound for the relative degree of an irreducible polynomial's root. -/
namespace Erdos478.QuadraticPencils
open Polynomial
noncomputable section

theorem degree_le_mul_relative {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [FiniteDimensional A B]
    {g : A[X]} (irred : Irreducible g) (mon : g.Monic) {x : C}
    (integral : IsIntegral B x) (root : aeval x g=0) :
    g.natDegree ≤ Module.finrank A B * (minpoly B x).natDegree := by
  let h := minpoly B x
  have ir : Irreducible h := minpoly.irreducible integral
  let : Fact (Irreducible h) := ⟨ir⟩
  let F := AdjoinRoot h
  let : FiniteDimensional B F := (AdjoinRoot.powerBasis ir.ne_zero).finite
  let : FiniteDimensional A F := Module.Finite.trans B F
  have dv : h ∣ g.map (algebraMap A B) := minpoly.dvd B x (by
    rw [←aeval_eq_aeval_map (IsScalarTower.algebraMap_eq A B C).symm]
    exact root)
  have van : aeval (AdjoinRoot.root h) g=0 := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq A B F).symm,AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr dv
  have hg := minpoly.eq_of_irreducible_of_monic irred van mon
  have ub := minpoly.natDegree_le (A:=A) (AdjoinRoot.root h)
  rw [←hg,←Module.finrank_mul_finrank A B F] at ub
  have deg : Module.finrank B F=h.natDegree := (AdjoinRoot.powerBasis ir.ne_zero).finrank
  simpa only [deg] using ub

open LocalSpacing

theorem relative_endpoint_degree {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {r k : ℕ} (positive : 0<k) {x : K} (root : aeval x (translatedGap ℚ r k)=0)
    (E : IntermediateField ℚ K) : k ≤ Module.finrank ℚ E*(minpoly E x).natDegree := by
  let : Algebra ℚ E := E.algebra'
  have h := degree_le_mul_relative (B:=E) (translated_irreducible r positive)
    (translated_degree ℚ r positive).monic (IsIntegral.of_finite E x) root
  rwa [(translated_degree ℚ r positive).natDegree_eq] at h

#print axioms degree_le_mul_relative
#print axioms relative_endpoint_degree
end
end Erdos478.QuadraticPencils
