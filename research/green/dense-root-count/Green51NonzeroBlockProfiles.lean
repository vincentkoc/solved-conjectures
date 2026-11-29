import Green51GradedMissingDirections
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Rows whose sums avoid every nonzero direction of a fixed binary subspace -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51DirectionProfiles Green51DirectionCounts Finset Polynomial
open scoped Classical Pointwise Polynomial
variable {V U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [DecidableEq U]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem avoid_all (B : Finset U) : (∀ x : {u : U // u≠0}, x.val∉B+B) ↔ B.card≤1 := by
  constructor
  · intro h
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have nz : a+b≠0 := fun eq => ne (add_right_cancel (eq.trans (ZModModule.add_self b).symm))
    exact h ⟨_,nz⟩ (add_mem_add ha hb)
  · intro h x hit
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
    obtain rfl := card_le_one.mp h _ ha _ hb
    exact x.property (eq.symm.trans (ZModModule.add_self _))

theorem polynomial_all (U : Type*) [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [DecidableEq U] :
    enumerator (fun x : {u : U // u≠0} => x.val)=1+C (Fintype.card U)*X := by
  ext k
  rw [←row_frequency]
  by_cases small : k≤1
  · have eq : (univ.filter (fun B : Finset U => (∀ x : {u : U // u≠0}, x.val∉B+B) ∧ B.card=k))=
        (univ : Finset U).powersetCard k := by
      ext B
      simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ,avoid_all]
      omega
    rw [eq,card_powersetCard,card_univ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl <;> simp [coeff_one]
  · have empty : (univ.filter (fun B : Finset U => (∀ x : {u : U // u≠0}, x.val∉B+B) ∧ B.card=k))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B
      simp only [mem_filter,mem_univ,true_and,avoid_all]; omega
    rw [empty,card_empty,coeff_add,coeff_one,coeff_C_mul_X]
    simp [show k≠0 by omega,show k≠1 by omega]

theorem linear_power_coeff (a m k : ℕ) :
    ((1+C a*X : ℕ[X])^m).coeff k=m.choose k*a^k := by
  have eq : ((X+C 1 : ℕ[X])^m).comp (C a*X)=(1+C a*X)^m := by simp [add_comm]
  rw [←eq,comp_C_mul_X_coeff,coeff_X_add_C_pow]
  simp [mul_comm]

theorem block_profile (L : U →ₗ[ZMod 2] V) (inj : Function.Injective L) (k : ℕ) :
    ∃ m : ℕ, Fintype.card V=m*Fintype.card U ∧
      (univ.filter (fun B : Finset V => (∀ x : {u : U // u≠0}, L x.val∉B+B) ∧ B.card=k)).card =
        m.choose k*(Fintype.card U)^k := by
  obtain ⟨m,ord,pol⟩ := embedded_polynomial L inj (fun x : {u : U // u≠0} => x.val)
  exact ⟨m,ord,by rw [row_frequency,pol,polynomial_all,linear_power_coeff]⟩

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.avoid_all
#print axioms Green51ExceptionalRoots.polynomial_all
#print axioms Green51ExceptionalRoots.linear_power_coeff
#print axioms Green51ExceptionalRoots.block_profile
