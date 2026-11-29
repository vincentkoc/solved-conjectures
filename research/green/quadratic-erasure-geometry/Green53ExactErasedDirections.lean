import Green53ErasureDimensionFamily
import Green53ExactFlatRanks
import Green53ProductDirectionKernel
import Green53CommonColourDoubles

/-! # Exact cardinality and two flat dimensions after removing a quadratic colour family -/

open scoped Pointwise

open Green53CommonShiftSpace Green53PolynomialColours Green53QuadraticProfiles Green53ColourProducts
open scoped Classical Pointwise
namespace Green53ErasedGeometry

local notation "F" => ZMod 2

theorem erased_quadratic_directions (u j : ℕ) (positive : 0<u) :
    ∃ k, 2*k=(u+1+j)*(u+1+j+1) ∧
      ∃ (q : Binary k → Binary (u+1+j)) (Y : Set (Binary (u+1+j))),
        (∀ i,Degree 2 (fun x => q x i)) ∧ uniform_fibres q ∧
        selected_doubles q Set.univ={0} ∧ Nat.card {v // v∉Y}=2^u ∧
        Nat.card (selected_doubles q Y)=1+(2^u-1)*2^j ∧
        FlatRanks (selected_doubles q Y) u (max u j) := by
  classical
  haveI : Nonempty (Fin u) := ⟨⟨0,positive⟩⟩
  obtain ⟨k,dim,⟨E⟩⟩ := erasure_models u j
  refine ⟨k,dim,E.value,E.kept,quadratic_coordinates E.value E.polar E.quadratic,E.balanced,?_,?_,?_,?_⟩
  · rw [full_doubles,show (⋂ y,cell E.value y + cell E.value y)=common_directions E.value from
      shared_doubles _ (uniform_surjective _ E.balanced)]
    exact Set.Subset.antisymm E.trivial (Set.singleton_subset_iff.mpr
      (fun x => ⟨x,rfl,by rw [add_zero]⟩))
  · simpa [Binary,Nat.card_eq_fintype_card] using Nat.card_congr E.missing
  · rw [E.shape,←Nat.card_congr (Equiv.Set.image _ _ E.unique),cone_card]
    simp [Binary,Nat.card_eq_fintype_card]
  · rw [E.shape]
    simpa [Binary] using image_ranks E.encode E.unique (cone_ranks (I:=Fin j) (V:=Binary u))

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.erased_quadratic_directions
