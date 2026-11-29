import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # An unordered chord bound for finite projective directions -/

open Finset
open scoped Classical LinearAlgebra.Projectivization

namespace Green33DistinctSecantBudget

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An affine point set that determines every projective direction has at
least one unordered pair per projective point. This includes vertical lines. -/
theorem pair_budget (P : Finset V)
    (h : ∀ z : V, z≠0 → ∃ c : K, c≠0 ∧ ∃ x∈P, ∃ y∈P, x-y=c • z) :
    Nat.card (ℙ K V) ≤ P.card.choose 2 := by
  classical
  choose c hc x hx y hy eq using fun p : ℙ K V => h p.rep p.rep_nonzero
  have ne (p : ℙ K V) : x p - y p ≠ 0 := (eq p).symm ▸ smul_ne_zero (hc p) p.rep_nonzero
  have rep (p : ℙ K V) : Projectivization.mk K (x p-y p) (ne p)=p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c p,(eq p).symm⟩).trans (Projectivization.mk_rep p)
  let pair (p : ℙ K V) : ↥(P.powersetCard 2) := ⟨{x p,y p},mem_powersetCard.mpr
    ⟨insert_subset (hx p) (singleton_subset_iff.mpr (hy p)),by simp [sub_ne_zero.mp (ne p)]⟩⟩
  have inj : Function.Injective pair := by
    intro a b ab
    have sets : ({x a,y a}:Set V)={x b,y b} := by
      simpa [pair] using congrArg (fun p : ↥(P.powersetCard 2) => (p.val:Set V)) ab
    rw [←rep a,←rep b]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    rcases Set.pair_eq_pair_iff.mp sets with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨1,by simp [e,f]⟩
    · exact ⟨-1,by simp [e,f]⟩
  have card := Nat.card_le_card_of_injective pair inj
  change Nat.card (ℙ K V) ≤ Nat.card ↥(P.powersetCard 2) at card
  rwa [Nat.card_eq_fintype_card (α:=↥(P.powersetCard 2)),Fintype.card_coe,card_powersetCard] at card

/-- The finite-field bound in fraction-free form. -/
theorem all_directions_bound [Finite V] (P : Finset V)
    (h : ∀ z : V, z≠0 → ∃ c : K, c≠0 ∧ ∃ x∈P, ∃ y∈P, x-y=c • z) :
    Nat.card V ≤ P.card.choose 2 * (Nat.card K-1) + 1 := by
  rw [Projectivization.card' K V]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (pair_budget P h)) _

#print axioms pair_budget
#print axioms all_directions_bound
end Green33DistinctSecantBudget
