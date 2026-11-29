import Green53SharpQuadraticTests
import Green53NumberedColourTests

/-! # Smallest selections and exact deletion threshold on the numbered Green 53 partition -/

open scoped Pointwise

open Function Green53PolynomialColours Green53QuadraticProfiles Green53CommonShiftSpace Finset
open scoped Classical Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2

theorem sharp_partition_tests (s : ℕ) (hs : 0<s) :
    ∃ k, 2*k=s*(s+1) ∧ ∀ r n, 0<r → r*k≤n →
      ∃ (A : Fin (2^(r*s)) → Set (Binary n)) (H : Submodule F (Binary n)),
        (⋃ i,A i)=Set.univ ∧ Pairwise (Disjoint on A) ∧
        (∀ i,Nat.card (A i)*2^(r*s)=2^n) ∧ Module.finrank F H+r*k=n ∧
        (∀ J : Finset (Fin (2^(r*s))), (⋂ i∈J,A i+A i)=(H : Set _) → s≤J.card) ∧
        (∃ J : Finset (Fin (2^(r*s))), J.card=s ∧ (⋂ i∈J,A i+A i)=(H : Set _)) ∧
        (∀ J : Finset (Fin (2^(r*s))), (2^(r*s)-J.card)*2^s < 2*2^(r*s) →
          (⋂ i∈J,A i+A i)=(H : Set _)) ∧
        ∃ J : Finset (Fin (2^(r*s))), (2^(r*s)-J.card)*2^s=2*2^(r*s) ∧
          (⋂ i∈J,A i+A i)≠(H : Set _) := by
  classical
  obtain ⟨k,size,models⟩ := sharp_quadratic_tests s hs
  refine ⟨k,size,fun r n hr hn => ?_⟩
  obtain ⟨q,H,_,bal,dim,least,⟨Y,sz,good⟩,robust,⟨T,cost,bad⟩⟩ := models r n hr hn
  let e : (Fin r → Binary s) ≃ Fin (2^(r*s)) :=
    Fintype.equivFinOfCardEq (by simp [Binary,pow_mul,Nat.mul_comm])
  let A := numbered_cell q e
  obtain ⟨cover,disj⟩ := partition_numbering q e
  have card (S : Finset (Fin r → Binary s)) : (e.finsetCongr S).card=S.card := by
    simp [Equiv.finsetCongr_apply]
  have inter (S : Finset (Fin r → Binary s)) :
      (⋂ i∈e.finsetCongr S,A i + A i)=selected_doubles q (S : Set _) := listed_intersection q e S
  refine ⟨A,H,cover,disj,fun i => bal (e.symm i),dim,?_,⟨e.finsetCongr Y,(card Y).trans sz,(inter Y).trans good⟩,
    ?_,e.finsetCongr T,?_,fun h => bad ((inter T).symm.trans h)⟩
  · intro J
    obtain ⟨S,rfl⟩ := e.finsetCongr.surjective J
    rw [inter,card]
    exact least S
  · intro J
    obtain ⟨S,rfl⟩ := e.finsetCongr.surjective J
    rw [inter,card]
    exact robust S
  · rwa [card]

end Green53ColourProducts

#print axioms Green53ColourProducts.sharp_partition_tests
