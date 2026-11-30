import Green51OddMatchingWalks

/-! # A perfect even matching or an odd cycle with constant private mark -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51MatchingParityExtremum
namespace Green51PrivateMatchingMixing

theorem mask_alternative (u : Mask) :
    (∃ b : Factor, (u.getLsbD (edgeIndex (edgeAt b 0)) ^^ u.getLsbD (edgeIndex (edgeAt b 1)) ^^
      u.getLsbD (edgeIndex (edgeAt b 2))) = false) ∨
    ∃ w : Walk, Valid w ∧ ∀ i, u.getLsbD (edgeIndex (w i)) = u.getLsbD (edgeIndex (w (i+1))) := by
  classical
  by_cases star : u∈stars
  · obtain ⟨w,ok,clear⟩ := star_walk u star
    exact Or.inr ⟨w,ok,fun i => (clear i).trans (clear (i+1)).symm⟩
  have pos : 0 < (cost u).toNat := by
    by_contra! no
    exact star ((cheap_masks u).1 (show (cost u).toNat < 3 by omega))
  have someRow : ∃ b : Factor, (rowCost u b).toNat≠0 := by
    by_contra! no
    simp [total_cost,no] at pos
  obtain ⟨b,hb⟩ := someRow
  let v (j : Fin 3) := u.getLsbD (edgeIndex (edgeAt b j))
  have logic (a b c : Bool) (h : (loss3 a b c).toNat≠0) :
      (a ^^ b ^^ c) = false ∨ (a=true ∧ b=true ∧ c=true) := by
    cases a <;> cases b <;> cases c <;> first | decide | exact (h rfl).elim
  rcases logic (v 0) (v 1) (v 2) hb with even|⟨a,d,c⟩
  · exact Or.inl ⟨b,even⟩
  · have marked (j : Fin 3) : v j=true := by fin_cases j <;> assumption
    exact Or.inr ⟨tripleWalk b,triple_walk b,fun i => (marked _).trans (marked _).symm⟩

theorem one_private_choice {β : Type*} [DecidableEq β] (P : Finset β) (size : P.card=1)
    (Q : Edge → Finset β) (sub : ∀ e,Q e ⊆ P) :
    (∃ M, IsMatching M ∧ M.card=3 ∧ bits Q M=∅) ∨
    ∃ w : Walk, Valid w ∧ ∀ i,bits Q {w i,w (i+1)}=∅ := by
  classical
  obtain ⟨z,eq⟩ := card_eq_one.mp size
  let u := encode (edgeMarks Q z)
  have read (e : Edge) : u.getLsbD (edgeIndex e)=decide (z∈Q e) := by simp [u,read_encode,edgeMarks]
  have empty (M : Finset Edge) (off : decide (z∈bits Q M)=false) : bits Q M=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have inc := (bits_subset _ _).trans (biUnion_subset.mpr (fun e (_ : e∈M) => sub e))
    have yz : y=z := mem_singleton.mp (eq ▸ inc hy)
    subst y
    simp [hy] at off
  rcases mask_alternative u with ⟨b,h⟩|⟨w,ok,h⟩
  · let e := edgeAt b
    have ef : e 0≠e 1 := fun h => (by decide : (0:Fin 3)≠1) (edgeAt_inj b _ _ h)
    have eg : e 0≠e 2 := fun h => (by decide : (0:Fin 3)≠2) (edgeAt_inj b _ _ h)
    have fg : e 1≠e 2 := fun h => (by decide : (1:Fin 3)≠2) (edgeAt_inj b _ _ h)
    have idm : matching b={e 0,e 1,e 2} := by
      ext j
      simp only [matching,mem_image,mem_univ,true_and,mem_insert,mem_singleton,Fin.exists_fin_succ,
        Fin.exists_fin_zero,or_false]
      simp [e,eq_comm]
    refine Or.inl ⟨matching b,(factors b).2,(factors b).1,empty _ ?_⟩
    rw [idm,read_triple Q z ef eg fg]
    simpa only [read] using h
  · refine Or.inr ⟨w,ok,fun i => empty _ ?_⟩
    rw [read_pair Q z (ok i).1,←read,←read,h i,Bool.xor_self]

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.mask_alternative
#print axioms Green51PrivateMatchingMixing.one_private_choice
