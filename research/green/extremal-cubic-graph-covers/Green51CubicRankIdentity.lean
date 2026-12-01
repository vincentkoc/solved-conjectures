import Green51OddPolynomialCoverSpectrum

/-! # The exact kernel criterion for a full cubic graph cover -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I : Type*} [Fintype I]

theorem rank_count (u b a z : I → K) (non : ∀ i,u i≠0) (odd : Algebra.trace F K 1=1) :
    (missed (fun i => cubic (u i) (b i) (a i) (z i))).card+
      2^(Module.finrank F (vertical (phases u b a)).ker)=2^(Module.finrank F (phases u b a).ker) := by
  classical
  rw [missed_coordinates u b a z non odd]
  have id := kernel_split (phases u b a)
  convert id using 2 <;> first | rfl | (congr 1;ext p;simp)

theorem full_iff (u b a z : I → K) (non : ∀ i,u i≠0) (odd : Algebra.trace F K 1=1) :
    missed (fun i => cubic (u i) (b i) (a i) (z i))=∅ ↔
      Module.finrank F (phases u b a).range =
        Module.finrank F K + Module.finrank F (vertical (phases u b a)).range := by
  classical
  have id := rank_count u b a z non odd
  have kr := (phases u b a).finrank_range_add_finrank_ker
  have kv := (vertical (phases u b a)).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at kr
  constructor
  · intro em;rw [em,card_empty,zero_add] at id
    have eq := Nat.pow_right_injective (a := 2) (by decide) id
    omega
  · intro r
    have eq : Module.finrank F (phases u b a).ker=Module.finrank F (vertical (phases u b a)).ker := by omega
    rw [eq] at id
    exact card_eq_zero.mp (by omega)

end Green51CubicRigidity

#print axioms Green51CubicRigidity.rank_count
#print axioms Green51CubicRigidity.full_iff
