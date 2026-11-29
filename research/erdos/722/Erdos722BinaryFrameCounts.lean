import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod

/-! # Frame counts for labelled subspaces in the binary slope space -/
namespace Erdos722.SlopeCensus
open Finset Module
noncomputable section

abbrev F := ZMod 2
abbrev Plane (n : ℕ) := Fin n → F
abbrev Frame (U V : Type*) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] :=
  {f : U →ₗ[F] V // Function.Injective f}

def frameCount (n k : ℕ) := ∏ i : Fin k, (2^n-2^i.val)
def basisCount (k : ℕ) := frameCount k k

variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- Fixing a source basis identifies injective maps with independent destination tuples. -/
def frameEquiv {ι : Type*} (b : Basis ι F U) :
    Frame U V ≃ {v : ι → V // LinearIndependent F v} := by
  have inj (v : ι → V) : Function.Injective (b.constr F v) ↔ LinearIndependent F v := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination]
    have app (x : U) : (b.constr F v) x=Finsupp.linearCombination F v (b.repr x) := by
      rw [Basis.constr_apply,Finsupp.linearCombination_apply]
    constructor
    · intro h x y eq
      apply b.repr.symm.injective
      apply h
      simpa only [app,LinearEquiv.apply_symm_apply] using eq
    · intro h x y eq
      exact b.repr.injective (h (by simpa only [app] using eq))
  exact (b.constr (M':=V) F).toEquiv.symm.subtypeEquiv (fun f => by
    simpa using inj ((b.constr F).symm f))

variable [Finite U] [Finite V]

theorem frame_card (bound : finrank F U≤finrank F V) :
    Nat.card (Frame U V)=frameCount (finrank F V) (finrank F U) := by
  rw [Nat.card_congr (frameEquiv (V:=V) (finBasis F U))]
  simpa only [frameCount,ZMod.card] using card_linearIndependent (K:=F) (V:=V) bound

theorem frame_card_all :
    Nat.card (Frame U V)=frameCount (finrank F V) (finrank F U) := by
  by_cases h : finrank F U≤finrank F V
  · exact frame_card h
  have small : finrank F V<finrank F U := by omega
  let : IsEmpty (Frame U V) := ⟨fun f => h (LinearMap.finrank_le_finrank_of_injective f.2)⟩
  rw [Nat.card_of_isEmpty]
  symm
  exact Finset.prod_eq_zero (mem_univ (⟨finrank F V,small⟩ : Fin (finrank F U))) (Nat.sub_self _)

#print axioms frameEquiv
#print axioms frame_card_all
end
end Erdos722.SlopeCensus
