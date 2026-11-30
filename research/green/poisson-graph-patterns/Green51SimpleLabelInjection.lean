import Green51SimplePatternInsertion
import Mathlib.Data.Fintype.CardEmbedding

/-! # Explicit collision loss when counting only injective labelings -/

open scoped Pointwise

open Finset
namespace Green51PoissonPatternCounts
open scoped Classical

theorem distinct_lower (N : ℕ) (k : ℕ) : N*N^k≤N*N.descFactorial k+k.choose 2*N^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : N*N.descFactorial k≤N.descFactorial (k+1)+k*N^k := by
      calc _ ≤ ((N-k)+k)*N.descFactorial k := Nat.mul_le_mul_right _ (by omega)
           _ = N.descFactorial (k+1)+k*N.descFactorial k := by rw [Nat.descFactorial_succ];ring
           _ ≤ _ := by gcongr;exact Nat.descFactorial_le_pow N k
    calc N*N^(k+1)=(N*N^k)*N := by ring
         _ ≤ (N*N.descFactorial k+k.choose 2*N^k)*N := Nat.mul_le_mul_right _ ih
         _ = N*(N*N.descFactorial k)+k.choose 2*N^(k+1) := by ring
         _ ≤ N*(N.descFactorial (k+1)+k*N^k)+k.choose 2*N^(k+1) := by gcongr
         _ = _ := by rw [Nat.choose_succ_succ];simp;ring

theorem injective_count (I X : Type*) [DecidableEq I] [Fintype I] [Fintype X] :
    (univ.filter (fun f : I→X => Function.Injective f)).card=(Fintype.card X).descFactorial (Fintype.card I) := by
  classical
  rw [←Fintype.card_subtype]
  exact (Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding I X)).trans Fintype.card_embedding_eq

noncomputable def labeled_density {k : ℕ} {X : Type*} [Fintype X] (E : Finset (Fin k×Fin k))
    (R : Fin k×Fin k→X→X→Prop) : ℝ :=
  ((univ.filter fun f : Fin k→X => Function.Injective f ∧ accepts E R f).card:ℝ)/
    (Fintype.card (Fin k→X):ℝ)

theorem injective_error {k : ℕ} {X : Type*} [Fintype X] [Nonempty X] (E : Finset (Fin k×Fin k))
    (R : Fin k×Fin k→X→X→Prop) :
    |pattern_density E R-labeled_density E R|≤(k.choose 2:ℝ)/(Fintype.card X:ℝ) := by
  classical
  let P := univ.filter fun f : Fin k→X => accepts E R f
  let Q := univ.filter fun f : Fin k→X => Function.Injective f ∧ accepts E R f
  let I := univ.filter fun f : Fin k→X => Function.Injective f
  have sub : Q⊆P := fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.2⟩
  have away : P\Q⊆Iᶜ := by
    intro f hf;obtain ⟨ok,no⟩ := mem_sdiff.mp hf
    exact mem_compl.mpr fun inj => no (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp inj).2,(mem_filter.mp ok).2⟩)
  have count := card_le_card away
  rw [card_sdiff_of_subset sub,card_compl] at count
  have cap := distinct_lower (Fintype.card X) k
  have ci : I.card=(Fintype.card X).descFactorial k := by simpa [I] using injective_count (Fin k) X
  have maps : Fintype.card (Fin k→X)=(Fintype.card X)^k := by simp
  rw [ci,maps] at count
  have sc := card_le_card sub
  have dc := Nat.descFactorial_le_pow (Fintype.card X) k
  have aux : (Fintype.card X)*(P.card-Q.card)≤k.choose 2*(Fintype.card X)^k := by
    calc _ ≤ (Fintype.card X)*((Fintype.card X)^k-(Fintype.card X).descFactorial k) := Nat.mul_le_mul_left _ count
         _ ≤ _ := by rw [Nat.mul_sub];omega
  have numer : (∑ f : Fin k→X,weight E R f)=(P.card:ℝ) := by simp [weight,P,←sum_filter]
  rw [pattern_density,labeled_density,numer,←sub_div]
  change |((P.card:ℝ)-Q.card)/(Fintype.card (Fin k→X):ℝ)|≤_
  rw [←Nat.cast_sub sc,abs_div,abs_of_nonneg (by positivity),abs_of_pos (by positivity),maps,Nat.cast_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_comm _ _ ▸ aux : (P.card-Q.card)*(Fintype.card X)≤_)

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.distinct_lower
#print axioms Green51PoissonPatternCounts.injective_count
#print axioms Green51PoissonPatternCounts.labeled_density
#print axioms Green51PoissonPatternCounts.injective_error
