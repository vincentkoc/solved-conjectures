import Green33IntervalCellCut

/-! A finite covering inequality for arithmetic progressions of any common step. -/
namespace Green33DenseProgressions
open Finset Green33IntervalBlocks
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem mem_cell {z d y : G} {L : ℕ} :
    y∈cell z d L ↔ ∃ i<L,z+i • d=y := by simp [cell]

private theorem triple_contains {z u d : G} {L l : ℕ} (size : l≤L)
    (meet : ¬ Disjoint (cell z d L) (cell u d l)) :
    cell u d l ⊆ cell (z-L • d) d (3*L) := by
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp meet
  obtain ⟨i,hi,hvi⟩ := mem_cell.mp hv
  obtain ⟨j,hj,hvj⟩ := mem_cell.mp hw
  intro y hy
  obtain ⟨s,hs,rfl⟩ := mem_cell.mp hy
  have idx : j≤L+i+s := by omega
  refine mem_cell.mpr ⟨L+i+s-j,by omega,?_⟩
  have sm := congrArg (fun n : ℕ => n • d) (Nat.sub_add_cancel idx)
  simp only [add_nsmul] at sm
  abel_nf at sm hvi hvj ⊢
  grind

/-- If each progression has at least its length divided by `C` marked
sites, their entire union has at most `3*C` times the total number of marks.
The step can have any order. -/
theorem arc_cover_bound (d : G) (F : Finset (G×ℕ)) (K : Finset G) (C : ℕ)
    (dense : ∀ p∈F,p.2≤C*(K∩cell p.1 d p.2).card) :
    (F.biUnion (fun p => cell p.1 d p.2)).card≤3*C*K.card := by
  classical
  induction F using Finset.strongInductionOn generalizing K with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨p,hp,hl⟩ := exists_mem_eq_sup F hne Prod.snd
    let I := cell p.1 d p.2
    let R := F.filter fun q => q≠p ∧ Disjoint I (cell q.1 d q.2)
    have proper : R ⊂ F := (filter_subset _ _).ssubset_of_ne (by
      intro eq
      have hpR : p∈F.filter (fun q => q≠p ∧ Disjoint I (cell q.1 d q.2)) := eq.symm ▸ hp
      exact (mem_filter.mp hpR).2.1 rfl)
    have rd (q) (hq : q∈R) : q.2≤C*((K\I)∩cell q.1 d q.2).card := by
      obtain ⟨hF,_,dis⟩ := mem_filter.mp hq
      have same : (K\I)∩cell q.1 d q.2=K∩cell q.1 d q.2 := by
        ext x
        simp only [mem_inter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hin => disjoint_left.mp dis hin h.2⟩,h.2⟩⟩
      rw [same]
      exact dense q hF
    have rc := ih R proper (K\I) rd
    let U := cell (p.1-p.2 • d) d (3*p.2)
    have incl : F.biUnion (fun q => cell q.1 d q.2) ⊆ U ∪ R.biUnion (fun q => cell q.1 d q.2) := by
      intro y hy
      obtain ⟨q,hq,hy⟩ := mem_biUnion.mp hy
      by_cases hr : q∈R
      · exact mem_union_right _ (mem_biUnion.mpr ⟨q,hr,hy⟩)
      apply mem_union_left
      apply triple_contains (hl ▸ le_sup (f:=Prod.snd) hq) _ hy
      intro dis
      by_cases eq : q=p
      · subst q
        exact disjoint_left.mp dis hy hy
      exact hr (mem_filter.mpr ⟨hq,eq,dis⟩)
    have uc : U.card ≤ 3*p.2 := by
      exact (card_image_le (s:=range (3*p.2))).trans_eq (card_range _)
    have cut : (K\I).card+(K∩I).card=K.card := card_sdiff_add_card_inter _ _
    calc
      _ ≤ U.card+(R.biUnion (fun q => cell q.1 d q.2)).card := (card_le_card incl).trans (card_union_le ..)
      _ ≤ 3*p.2+3*C*(K\I).card := Nat.add_le_add uc rc
      _ ≤ 3*(C*(K∩I).card)+3*C*(K\I).card := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (dense p hp)) _
      _ = _ := by rw [←cut];ring

#print axioms mem_cell
#print axioms arc_cover_bound
end Green33DenseProgressions
