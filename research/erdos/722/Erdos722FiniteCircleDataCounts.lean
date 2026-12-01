import Erdos722InterpolatingCircleCharts
import Erdos722SubfieldInterpolationRanks

/-! Exact completion count for a partial circle embedding, with no
consistency or characteristic compatibility assumed on its point data. -/
namespace Erdos722.CircleInterpolation
open Finset Matrix OnePoint SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem circle_data_count (ep : E≠⊤) (ec : 2<Fintype.card E) (a : GL (Fin 2) K) (b : GL (Fin 2) L)
    (S : Finset K) (w : K → L) {p e d n : ℕ} (base : 2≤p) (positive : 0<e)
    (sg : Nat.card (generated S)=p^e) (sk : Nat.card K=p^d) (sl : Nat.card L=p^n) :
    Nat.card {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u}=
      if Nat.card E=Nat.card F ∧ d∣n ∧ ∃ f : generated S →+* L,respects S w f then d/e else 0 := by
  classical
  by_cases eq : Nat.card E=Nat.card F
  · rw [←Nat.card_congr (dataEquiv E F ep ec eq a b S w),data_count S w base positive sg sk sl]
    simp only [eq,true_and]
  · have := value_mismatch E F ep ec eq a b S w
    rw [if_neg (fun h ↦ eq h.1),Nat.card_of_isEmpty]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

noncomputable def dataDegree (S : Finset K) : ℕ := by
  let := ZMod.algebra (generated S) p
  exact Module.finrank (ZMod p) (generated S)

omit [DecidableEq K] in
theorem generated_order (S : Finset K) : Nat.card (generated S)=p^(dataDegree p S) := by
  classical
  let := ZMod.algebra (generated S) p
  let : Fintype (generated S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (FiniteField.pow_finrank_eq_card p (generated S)).symm

omit [DecidableEq K] in
theorem data_degree_positive (S : Finset K) : 0<dataDegree p S := by
  let := ZMod.algebra (generated S) p
  exact Module.finrank_pos

theorem prime_circle_data_count (ep : E≠⊤) (ec : 2<Fintype.card E) (a : GL (Fin 2) K) (b : GL (Fin 2) L)
    (S : Finset K) (w : K → L) {d n : ℕ} (sk : Nat.card K=p^d) (sl : Nat.card L=p^n) :
    Nat.card {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u}=
      if Nat.card E=Nat.card F ∧ d∣n ∧ ∃ f : generated S →+* L,respects S w f then d/(dataDegree p S) else 0 :=
  circle_data_count E F ep ec a b S w (Fact.out : p.Prime).two_le (data_degree_positive p S) (generated_order p S) sk sl

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.circle_data_count
#print axioms Erdos722.CircleInterpolation.dataDegree
#print axioms Erdos722.CircleInterpolation.generated_order
#print axioms Erdos722.CircleInterpolation.data_degree_positive
#print axioms Erdos722.CircleInterpolation.prime_circle_data_count
