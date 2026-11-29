import Green51DirectRootFibres
import Green51ManyQuarterSizeRoots
import Mathlib.Data.Nat.Prime.Basic

/-! # The maximum cardinality of a one-hole root and the exact equality condition -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem row_nonempty {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u) :
    B.Nonempty := by
  have h : (0:V)∈B+B := only ▸ mem_erase.mpr ⟨hu.symm,mem_univ _⟩
  obtain ⟨b,hb,_,_,_⟩ := mem_add.mp h
  exact ⟨b,hb⟩

theorem factors_maximum {c d : ℕ} (pos : 0<c*d) :
    c+d≤c*d+1 ∧ (c+d=c*d+1 ↔ c=1 ∨ d=1) := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at pos : c≠0)
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at pos : d≠0)
  subst_vars
  simp only [Nat.succ_eq_add_one,add_mul,mul_add,one_mul,mul_one]
  constructor
  · omega
  · constructor
    · intro eq
      have : c*d=0 := by omega
      rcases Nat.mul_eq_zero.mp this with h|h <;> omega
    · rintro (h|h)
      · have : c=0 := by omega
        simp [this,add_comm]
      · have : d=0 := by omega
        simp [this]

theorem maximum_iff_singleton {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) :
    A.card≤B.card+1 ∧ (A.card=B.card+1 ↔ (rows A 0).card=1 ∨ (rows A 1).card=1) := by
  have e := root_card_product hu only root
  have pos := card_pos.mpr (row_nonempty hu only)
  rw [←e] at pos ⊢
  rw [root_card_sum]
  exact factors_maximum pos

theorem maximum_root_size {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod 2 × V), A+A=modified B ∧ A.card=k} (B.card+1) := by
  refine ⟨⟨slab {0} B,rfl,singleton_root_size B⟩,?_⟩
  rintro k ⟨A,root,rfl⟩
  exact (maximum_iff_singleton hu only root).1

theorem prime_singleton {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    (prime : B.card.Prime) {A : Finset (ZMod 2 × V)} (root : A+A=modified B) :
    (rows A 0).card=1 ∨ (rows A 1).card=1 := by
  rw [←root_card_product hu only root] at prime
  rcases Nat.prime_mul_iff.mp prime with h|h
  · exact Or.inr h.2
  · exact Or.inl h.2

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.row_nonempty
#print axioms Green51OneHoleRoots.factors_maximum
#print axioms Green51OneHoleRoots.maximum_iff_singleton
#print axioms Green51OneHoleRoots.maximum_root_size
#print axioms Green51OneHoleRoots.prime_singleton
