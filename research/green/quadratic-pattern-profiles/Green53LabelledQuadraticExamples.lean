import Green53BalancedCommonCodimension

/-! # Equal cells with an exact common sumset and a single linear colour -/

open scoped Pointwise

open Function Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical Pointwise
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2

theorem labelled_quadratic_examples (d : ℕ) :
    ∃ k, 2*k=d*(d+1) ∧ ∀ n, k ≤ n →
      ∃ (q : Binary n → Binary d) (e : Binary d ≃ Fin (2^d))
        (A : Fin (2^d) → Set (Binary n)) (H Z : Submodule F (Binary n)),
        (∀ i, Degree 2 (fun x => q x i)) ∧ (∀ i x, x∈A i ↔ e (q x)=i) ∧
        (⋃ i,A i)=Set.univ ∧ Pairwise (Disjoint on A) ∧
        (∀ i, Nat.card (A i) * 2^d = 2^n) ∧
        (⋂ i, A i + A i) = (H : Set (Binary n)) ∧ Module.finrank F H+k=n ∧
        A (e 0) = (Z : Set (Binary n)) ∧ Module.finrank F Z+d=n := by
  classical
  obtain ⟨k,dim,models⟩ := balanced_common_codimension d
  refine ⟨k,dim,fun n hn => ?_⟩
  obtain ⟨q,H,degree,bal,common,rk,Z,hZ,rZ⟩ := models n hn
  let e : Binary d ≃ Fin (2^d) := Fintype.equivFinOfCardEq (by simp [Binary])
  let A (i : Fin (2^d)) : Set (Binary n) := {x | q x=e.symm i}
  have label (i x) : x∈A i ↔ e (q x)=i := by
    change q x=e.symm i ↔ e (q x)=i
    exact ⟨fun h => (congrArg e h).trans (e.apply_symm_apply i),
      fun h => (e.symm_apply_apply _).symm.trans (congrArg e.symm h)⟩
  refine ⟨q,e,A,H,Z,degree,label,Set.eq_univ_of_forall (fun x =>
    Set.mem_iUnion.mpr ⟨e (q x),(label _ _).mpr rfl⟩),?_,fun i => bal (e.symm i),?_,rk,?_,rZ⟩
  · intro i j ij
    exact Set.disjoint_left.mpr (fun {x} hi hj => ij (((label _ _).mp hi).symm.trans ((label _ _).mp hj)))
  · rw [← common]
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro all y
      simpa [A] using all (e y)
    · intro all i
      exact all (e.symm i)
  · ext x
    simpa [A] using hZ x

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.labelled_quadratic_examples
