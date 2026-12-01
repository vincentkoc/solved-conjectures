import Green51PolynomialObservationCells

/-! # the normalization change on excluding the zero first coordinate -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

noncomputable def kept {K V : Type*} [Zero K] [Fintype K] (f : K×K → V) (v : V) : Finset (K×K) :=
  univ.filter (fun p => p.1≠0 ∧ f p=v)

theorem mem_kept {K V : Type*} [Zero K] [Fintype K] (f : K×K → V) (v : V) (p : K×K) :
    p∈kept f v ↔ p.1≠0 ∧ f p=v := by simp [kept]

theorem normalization_error {a b q : ℝ} (large : 1 < q) (na : 0 ≤ a) (ab : a ≤ b)
    (ba : b ≤ a+q) (cap : a ≤ q^2) : |a/((q-1)*q)-b/q^2| ≤ 1/(q-1) := by
  have qp : 0 < q := by linarith
  have hp : 0 < q-1 := by linarith
  have eq : a/((q-1)*q)-b/q^2 = a/(q^2*(q-1))-(b-a)/q^2 := by field_simp; ring
  have first : a/(q^2*(q-1)) ≤ 1/(q-1) := by
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cap hp.le
  have second : (b-a)/q^2 ≤ 1/(q-1) := by
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show b-a ≤ q by linarith) hp.le,qp]
  have f0 := div_nonneg na (mul_nonneg (sq_nonneg q) hp.le)
  have s0 := div_nonneg (sub_nonneg.mpr ab) (sq_nonneg q)
  rw [eq,abs_le]
  constructor <;> linarith

theorem nonvertical_error {K V : Type*} [Field K] [Fintype K] [Fintype V] [AddCommGroup V] [Module F V]
    (f : K×K → V) (v : V) :
    |((kept f v).card:ℝ)/(((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ))-
      Green51TwistedGraphs.mass f v| ≤ 1/((Fintype.card K:ℝ)-1) := by
  classical
  let A := kept f v
  let B := univ.filter (fun p : K×K => f p=v)
  let Z := ({0} : Finset K) ×ˢ (univ : Finset K)
  have ab : A⊆B := fun p hp => mem_filter.mpr ⟨mem_univ _,((mem_kept f v p).mp hp).2⟩
  have cover : B⊆A∪Z := by
    intro p hp
    by_cases h : p.1=0
    · exact mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr h,mem_univ _⟩)
    · exact mem_union_left _ ((mem_kept f v p).mpr ⟨h,(mem_filter.mp hp).2⟩)
  have zc : Z.card=Fintype.card K := by simp [Z]
  have ba := (card_le_card cover).trans (card_union_le A Z)
  rw [zc] at ba
  have cap : A.card ≤ (Fintype.card K)^2 := by
    simpa only [Fintype.card_prod,pow_two] using card_le_univ A
  unfold Green51TwistedGraphs.mass
  rw [Fintype.card_prod,Nat.cast_mul,←pow_two]
  apply normalization_error (by exact_mod_cast (Fintype.one_lt_card (α := K))) (Nat.cast_nonneg _)
  · exact_mod_cast card_le_card ab
  · exact_mod_cast ba
  · exact_mod_cast cap

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.mem_kept
#print axioms Green51CubicRelationRanks.normalization_error
#print axioms Green51CubicRelationRanks.nonvertical_error
