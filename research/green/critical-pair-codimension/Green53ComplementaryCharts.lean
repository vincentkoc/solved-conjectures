import Green53TransportedHalfMasks
import Green53ProperMaskProducts

/-! # Complementary spanning masks for every number of bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem complementary_charts {K : ℕ} (three : 3≤K) :
    let m := Fintype.card (Cube (K-1))
    ∃ (S : Fin K→Finset (Cube K)) (w : Cube K) (g : Fin K→Fin m→Cube K),
      balanced_product S ∧ (∀ i,2*(S i).card=Fintype.card (Cube K)) ∧ (∀ i,0∈S i) ∧
      (∀ i,∀ ⦃x⦄,x∈S i → ∀ y∈S i,x+y≠w) ∧
      (∀ i j,g i j∈S i) ∧ ∀ i,Function.Surjective (combine (g i)) := by
  classical
  obtain ⟨q,t,hq,ht,pair,same,bad⟩ := paired_functions (K-1)
  obtain ⟨nq,nt⟩ := bad (by omega)
  let e : (Cube (K-1)×F)≃ₗ[F] Cube K := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
    omega)
  let A := (graph_mask q).map e.toEquiv.toEmbedding
  let B := (graph_mask t).map e.toEquiv.toEmbedding
  obtain ⟨ca,za,na,ga⟩ := mapped_graph_data e q hq nq
  obtain ⟨cb,zb,nb,gb⟩ := mapped_graph_data e t ht nt
  let S (i : Fin K) := if i.val<K/2 then A else B
  have parity : Even K ∨ A=B := by
    by_cases h : Even K
    · exact Or.inl h
    · apply Or.inr
      have hm : Even (K-1) := by rw [Nat.even_iff] at h ⊢; omega
      dsimp [A,B]; rw [same hm]
  have generators (i : Fin K) : ∃ g : Fin (Fintype.card (Cube (K-1)))→Cube K,
      (∀ j,g j∈S i) ∧ Function.Surjective (combine g) := by
    dsimp only [S]; split <;> assumption
  choose g inside onto using generators
  refine ⟨S,e (0,1),g,balanced_choices three A B ca cb (fun u ne => paired_graphs e pair ne) parity,
    ?_,?_,?_,inside,onto⟩
  · intro i
    dsimp only [S]; split <;> assumption
  · intro i
    dsimp only [S]; split <;> assumption
  · intro i
    dsimp only [S]; split <;> assumption

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.complementary_charts
