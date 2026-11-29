import Green51LabelledFibreRelations

/-! # Ordered indices for a four-point completion -/

open scoped Pointwise

namespace Green51PossibleRootFibres

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def labelsFromList (xs : List V) (u : V) (i : ℕ) : V :=
  if i = xs.length then u else xs.getD i 0

theorem layout_of_list {xs : List V} {u : V} (four : 4 ≤ xs.length) (simple : xs.Nodup)
    (nonzero : u ≠ 0) (apart : ∀ x ∈ xs, ∀ y ∈ xs, x+y ≠ u)
    (initial : xs.getD 0 0 + xs.getD 1 0 + (xs.getD 2 0 + xs.getD 3 0) = u)
    (complete : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ a ∈ xs, ∃ b ∈ xs,
      a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x+y+(a+b) = u) :
    Layout xs.length (labelsFromList xs u) := by
  have label {i : ℕ} (hi : i < xs.length) : labelsFromList xs u i = xs[i] := by
    simp only [labelsFromList,if_neg hi.ne,List.getD_eq_getElem xs 0 hi]
  have hole : labelsFromList xs u xs.length = u := by simp [labelsFromList]
  refine ⟨four,by simpa only [hole] using nonzero,?_,?_,?_,?_⟩
  · intro i j hi hj diff
    rw [label hi,label hj,ne_eq,simple.getElem_inj_iff]
    exact diff
  · intro i j hi hj
    rw [label hi,label hj,hole]
    exact apart _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  · simpa [labelsFromList,show 0 ≠ xs.length by omega,show 1 ≠ xs.length by omega,
      show 2 ≠ xs.length by omega,show 3 ≠ xs.length by omega] using initial
  · intro i j ij jk
    have ik := ij.trans jk
    obtain ⟨a,ha,b,hb,ab,ia,ib,ja,jb,eq⟩ := complete _ (List.getElem_mem ik) _
      (List.getElem_mem jk) (fun e => ij.ne (simple.getElem_inj_iff.mp e))
    obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨w,hw,rfl⟩ := List.mem_iff_getElem.mp hb
    have vw := mt simple.getElem_inj_iff.mpr ab
    have iv := mt simple.getElem_inj_iff.mpr ia
    have iw := mt simple.getElem_inj_iff.mpr ib
    have jv := mt simple.getElem_inj_iff.mpr ja
    have jw := mt simple.getElem_inj_iff.mpr jb
    rcases lt_or_gt_of_ne vw with lt|gt
    · exact ⟨v,w,lt,hw,by simp [disjointPairs,iv,iw,jv,jw],
        by simpa only [label ik,label jk,label hv,label hw,hole] using eq⟩
    · exact ⟨w,v,gt,hv,by simp [disjointPairs,iv,iw,jv,jw],
        by simpa only [label ik,label jk,label hv,label hw,hole,add_comm xs[w] xs[v]] using eq⟩

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.labelsFromList
#print axioms Green51PossibleRootFibres.layout_of_list
