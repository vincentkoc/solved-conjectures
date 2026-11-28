import Erdos722UniversalPathTranslations

/-! # Agreement loci of point isomorphisms between compatible completions -/

namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {Q : Rule I} {M : Matching I}
variable {P T : Rule (I × Fibre)}

/-- Two fibre translations giving isomorphisms have a completion-closed agreement locus. -/
theorem agreement_closed (src : Compatible Q M P) (t u : I → Fibre)
    (it : (pointForm 1 1 t).finsetCongr.finsetCongr P.blocks=T.blocks)
    (iu : (pointForm 1 1 u).finsetCongr.finsetCongr P.blocks=T.blocks)
    {i j k : I} (hi : t i=u i) (hj : t j=u j) (hk : t k=u k) :
    t (Q.complete i j k)=u (Q.complete i j k) := by
  have l := completion_of_blocks P T (pointForm 1 1 t) it (i,0) (j,0) (k,0)
  have r := completion_of_blocks P T (pointForm 1 1 u) iu (i,0) (j,0) (k,0)
  let a := P.complete (i,0) (j,0) (k,0)
  have app (v : I → Fibre) (x : I × Fibre) : pointForm (1 : Perm I) 1 v x=(x.1,x.2+v x.1) := by
    change (x.1,move 1 x.2+v x.1)=_
    rw [move_one]
  rw [app,app,app,app] at l r
  rw [hi,hj,hk] at l
  have eq := congrArg Prod.snd (l.trans r.symm)
  have eq' : t a.1=u a.1 := add_left_cancel eq
  have proj : a.1=Q.complete i j k := src.project ..
  rwa [proj] at eq'

/-- A nonempty proper affine-closed point set in the binary cube occupies at most half the base. -/
theorem closed_cube_half {d : ℕ} (C : Finset (Cube d))
    (law : ∀ x∈C, ∀ y∈C, ∀ z∈C, x+y+z∈C) (proper : C≠univ) :
    2*C.card≤2^d := by
  classical
  by_cases empty : C=∅
  · simp [empty]
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨b,hb⟩ : ∃ b, b∉C := by
    by_contra! inside
    exact proper (eq_univ_of_forall inside)
  let f (x : Cube d) := x+a+b
  have bad (x : Cube d) (hx : x∈C) : f x∉C := by
    intro mem
    have e := law x hx a ha (f x) mem
    have zero (x : Cube d) : x+x=0 := by funext j; exact CharTwo.add_self_eq_zero _
    have simpEq : x+a+f x=(x+x)+(a+a)+b := by dsimp [f]; ac_rfl
    rw [simpEq,zero,zero,zero_add,zero_add] at e
    exact hb e
  have inj : Function.Injective f := fun _ _ h => add_right_cancel (add_right_cancel h)
  have bound := card_le_card_of_injOn f (s:=C) (t:=univ\C)
    (fun x hx => mem_sdiff.mpr ⟨mem_univ _,bad x hx⟩) inj.injOn
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at bound
  have whole : C.card≤Fintype.card (Cube d) := card_le_univ _
  simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] at bound whole
  omega

#print axioms agreement_closed
#print axioms closed_cube_half
end
end Erdos722.PathTransport
