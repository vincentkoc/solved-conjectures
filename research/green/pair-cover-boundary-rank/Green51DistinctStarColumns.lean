import Green51ResidualEdgeColours

/-! # Two distinct nonzero residual colours supply two independent star columns -/

open scoped Pointwise

open Finset Submodule Module Green53ParityThreshold
open scoped BigOperators Pointwise Classical
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem two_columns (U S : Submodule F (Word n)) (us : U≤ S) {x y : Word n} (xs : x∈S) (ys : y∈S)
    (xn : U.mkQ x≠0) (yn : U.mkQ y≠0) (ne : U.mkQ x≠U.mkQ y) :
    Module.finrank F U+2≤ Module.finrank F S := by
  let L := U⊔F ∙ x
  have outside : x∉U := fun h => xn ((Submodule.Quotient.mk_eq_zero U).mpr h)
  have yout : y∉L := by
    intro h
    rcases binary_step U x y h with uy|yx
    · exact yn ((Submodule.Quotient.mk_eq_zero U).mpr uy)
    · have eq : U.mkQ y+U.mkQ x=0 := by
        rw [←map_add]
        exact (Submodule.Quotient.mk_eq_zero U).mpr yx
      apply ne
      calc _ = (U.mkQ y+U.mkQ x)+U.mkQ x := by rw [eq,zero_add]
           _ = _ := by rw [add_assoc,ZModModule.add_self,add_zero]
  have lsub : L≤ S := sup_le us ((Submodule.span_singleton_le_iff_mem _ S).mpr xs)
  have both : L⊔F ∙ y≤ S := sup_le lsub ((Submodule.span_singleton_le_iff_mem _ S).mpr ys)
  have d := Submodule.finrank_mono both
  rw [rank_step L yout,show Module.finrank F L=Module.finrank F U+1 from rank_step U outside] at d
  omega

theorem independent_fork (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n))
    {c i j : V} (it : i∈T.erase c) (jt : j∈T.erase c)
    (xin : U.mkQ (Q c i)≠0) (yin : U.mkQ (Q c j)≠0) (ne : U.mkQ (Q c i)≠U.mkQ (Q c j)) :
    ∃ (I : Finset V) (S : Submodule F (Word n)),I⊆T.erase c ∧ 2≤ I.card ∧
      Module.finrank F S=Module.finrank F U+I.card ∧ ∀ z∈S,∃ J⊆I,z+(∑ j∈J,Q c j)∈U := by
  obtain ⟨I,S,inc,us,cols,dim,rep⟩ := column_basis U (Q c) (T.erase c)
  have h := two_columns U S us (cols i it) (cols j jt) xin yin ne
  exact ⟨I,S,inc,by omega,dim,rep⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.two_columns
#print axioms Green51BoundaryRank.independent_fork
