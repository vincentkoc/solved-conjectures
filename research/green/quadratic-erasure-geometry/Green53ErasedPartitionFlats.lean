import Green53PaddedErasureGeometry
import Green53NumberedColourTests

/-! # Sharp linear and affine dimensions in a common sumset of numbered cells -/

open scoped Pointwise

open Function Green53QuadraticProfiles Green53PolynomialColours Green53CommonShiftSpace Green53ColourProducts
open scoped Pointwise Classical
namespace Green53ErasedGeometry

local notation "F" => ZMod 2

theorem erased_partition_flats (u j : ℕ) (hu : 0<u) : ∃ k, 2*k=(u+1+j)*(u+1+j+1) ∧
    ∀ n, k≤n → ∃ (A : Fin (2^(u+1+j)) → Set (Binary n)) (J : Finset (Fin (2^(u+1+j))))
      (H : Submodule F (Binary n)), (⋃ i,A i)=Set.univ ∧ Pairwise (Disjoint on A) ∧
      (∀ i,Nat.card (A i)*2^(u+1+j)=2^n) ∧ (⋂ i,A i+A i)=(H : Set _) ∧
      Module.finrank F H=n-k ∧ 2^(u+1+j)-J.card=2^u ∧
      Nat.card (⋂ i∈J,A i+A i)=(1+(2^u-1)*2^j)*2^(n-k) ∧
      FlatRanks (⋂ i∈J,A i+A i) (u+(n-k)) (max u j+(n-k)) := by
  classical
  obtain ⟨k,dim,models⟩ := padded_erasure_geometry u j hu
  refine ⟨k,dim,fun n le => ?_⟩
  obtain ⟨q,Y,H,_,bal,all,rank,missing,count,ranks⟩ := models n le
  let e : Binary (u+1+j) ≃ Fin (2^(u+1+j)) := Fintype.equivFinOfCardEq (by simp [Binary])
  let A := numbered_cell q e
  obtain ⟨cover,disj⟩ := partition_numbering q e
  let J := e.finsetCongr Y.toFinset
  have restricted : (⋂ i∈J,A i+A i)=selected_doubles q Y := by
    simpa only [Set.coe_toFinset] using listed_intersection q e Y.toFinset
  have total : (⋂ i,A i+A i)=selected_doubles q Set.univ := by
    have h := listed_intersection q e Finset.univ
    simpa only [Equiv.finsetCongr_apply,Finset.map_univ_equiv,Set.mem_iInter,Finset.mem_univ,
      Set.iInter_true,Finset.coe_univ] using h
  have sz : J.card=Fintype.card Y := by simp [J,Equiv.finsetCongr_apply,Set.toFinset_card]
  have sizes (i : Fin (2^(u+1+j))) : Nat.card (A i)*2^(u+1+j)=2^n := by
    have v : Nat.card (Binary (u+1+j))=2^(u+1+j) := by simp [Binary,Nat.card_eq_fintype_card]
    have x : Nat.card (Binary n)=2^n := by simp [Binary,Nat.card_eq_fintype_card]
    rw [←v,←x]
    exact bal (e.symm i)
  refine ⟨A,J,H,cover,disj,sizes,total.trans all,rank,?_,restricted ▸ count,restricted ▸ ranks⟩
  rw [sz]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fun,
    Fintype.card_fin,ZMod.card] using missing

theorem two_erased_colours (j : ℕ) : ∃ k, 2*k=(j+2)*(j+3) ∧
    ∃ (A : Fin (2^(j+2)) → Set (Binary k)) (J : Finset (Fin (2^(j+2)))),
      (⋃ i,A i)=Set.univ ∧ Pairwise (Disjoint on A) ∧
      (∀ i,Nat.card (A i)*2^(j+2)=2^k) ∧ (⋂ i,A i+A i)={0} ∧ 2^(j+2)-J.card=2 ∧
      Nat.card (⋂ i∈J,A i+A i)=1+2^j ∧ FlatRanks (⋂ i∈J,A i+A i) 1 (max 1 j) := by
  have eq' : 1+1+j=j+2 := by omega
  obtain ⟨k,dim,model⟩ := erased_partition_flats 1 j (by decide)
  rw [eq'] at dim model
  obtain ⟨A,J,H,cover,disj,bal,full,rk,sz,count,ranks⟩ := model k le_rfl
  have hH : H=⊥ := Submodule.finrank_eq_zero.mp (by simpa using rk)
  refine ⟨k,by simpa [Nat.add_assoc] using dim,A,J,cover,disj,bal,?_,by simpa using sz,?_,?_⟩
  · simpa [hH] using full
  · simpa using count
  · simpa using ranks

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.erased_partition_flats
#print axioms Green53ErasedGeometry.two_erased_colours
