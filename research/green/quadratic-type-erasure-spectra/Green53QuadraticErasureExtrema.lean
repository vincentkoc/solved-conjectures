import Green53NumberedMaskProfiles

/-! # The extremal common differences for ordered erasures in a numbered partition -/

open scoped Pointwise

open Function Green53QuadraticProfiles Green53ColourProducts Green53CommonShiftSpace
open scoped Classical Pointwise BigOperators
namespace Green53MaskSpectrum

theorem quadratic_erasure_extrema (d : ℕ) : ∃ n, 2*n=(d+1)*(d+2) ∧
    ∃ (A : Fin (2^(d+1))→Set (Binary n)) (tag : Fin (2^(d+1))→ℕ),
      (⋃ i,A i)=Set.univ ∧ Pairwise (Disjoint on A) ∧
      (∀ i,Nat.card (A i)*2^(d+1)=2^n) ∧
      (∀ J : Set (Fin (2^(d+1))), (∃ i∈J,tag i=0) →
        Nat.card (⋂ i∈J,A i+A i)=rank_schedule 2 (type_flags d tag J) (fun _ => 1) 1) ∧
      ∀ r,r≤d → ∃ L R : Set (Fin (2^(d+1))), (∃ i∈L,tag i=0) ∧ (∃ i∈R,tag i=0) ∧
        type_flags d tag L=List.replicate r false++List.replicate (d-r) true ∧
        type_flags d tag R=List.replicate (d-r) true++List.replicate r false ∧
        Nat.card (⋂ i∈R,A i+A i)=2^(∑ i∈Finset.range r,(d-r+1+i)) ∧
        ∀ J : Set (Fin (2^(d+1))), (∃ i∈J,tag i=0) → (type_flags d tag J).count false=r →
          Nat.card (⋂ i∈L,A i+A i) ≤ Nat.card (⋂ i∈J,A i+A i) ∧
          Nat.card (⋂ i∈J,A i+A i) ≤ Nat.card (⋂ i∈R,A i+A i) := by
  classical
  obtain ⟨n,dim,⟨E⟩⟩ := mask_models d
  let e : Binary (d+1)≃Fin (2^(d+1)) := Fintype.equivFinOfCardEq (by simp [Binary])
  let A := numbered_cell E.value e
  have card (i : Fin (2^(d+1))) : Nat.card (A i)*2^(d+1)=2^n := by
    rw [←E.order,←show Nat.card (Binary n)=2^n from by simp [Binary,Nat.card_eq_fintype_card]]
    exact E.balanced (e.symm i)
  obtain ⟨cover,disj⟩ := partition_numbering E.value e
  have old (J : Set (Fin (2^(d+1)))) (hit : ∃ i∈J,(E.tag ∘ e.symm) i=0) :
      ∃ v∈e ⁻¹' J,E.tag v=0 := by
    obtain ⟨i,hi,he⟩ := hit
    exact ⟨e.symm i,by simpa using hi,he⟩
  refine ⟨n,dim,A,E.tag ∘ e.symm,cover,disj,card,?_,?_⟩
  · intro J hit
    rw [listed_doubles,reindex_bits,←weight_one,E.law _ (by simpa [seen] using old J hit)]
  · intro r hr
    obtain ⟨L,R,l0,r0,lf,rf,rc,best⟩ := extremal_selections E r hr
    have up (Y : Set (Binary (d+1))) (hit : ∃ v∈Y,E.tag v=0) :
        ∃ i∈e '' Y,(E.tag ∘ e.symm) i=0 := by
      obtain ⟨v,hv,he⟩ := hit
      exact ⟨e v,⟨v,hv,rfl⟩,by simpa using he⟩
    refine ⟨e '' L,e '' R,up L l0,up R r0,(image_bits ..).trans lf,(image_bits ..).trans rf,?_,?_⟩
    · rw [listed_doubles,e.injective.preimage_image]; exact rc
    · intro J hit cnt
      rw [reindex_bits] at cnt
      simpa only [A,listed_doubles,e.injective.preimage_image,weight_one] using
        best (e ⁻¹' J) (old J hit) cnt (fun _ => 1)

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.quadratic_erasure_extrema
