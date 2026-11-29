import Green51DirectionColumns

/-! # The support of a nonzero binary relation -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51DirectionColumns
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] {I:Type*} [Fintype I]
theorem relation_weight (v:I → G) (inj:Function.Injective v) (nz:∀ i,v i≠0)
    (x:(matrix v).ker) (ne:x≠0) : 3≤(univ.filter (fun i => x.val i=1)).card := by
  classical
  let S := univ.filter (fun i => x.val i=1)
  have bit : ∀ i,x.val i=if i∈S then 1 else 0 := by
    intro i
    have e := (show ∀ a:F,a=0 ∨ a=1 by decide) (x.val i)
    rcases e with e|e <;> simp [S,e]
  have nonempty : S.Nonempty := by
    by_contra! empty
    apply ne
    apply Subtype.ext
    funext i
    simpa [empty] using bit i
  have eq := x.property
  change (∑ i:I,x.val i • v i)=0 at eq
  simp only [bit,ite_smul,one_smul,zero_smul,←sum_filter] at eq
  have f : univ.filter (fun i:I => i∈S)=S := by ext i;simp
  rw [f] at eq
  change 3≤S.card
  by_contra! few
  have pos := card_pos.mpr nonempty
  rcases (show S.card=1 ∨ S.card=2 by omega) with one|two
  · obtain ⟨i,e⟩ := card_eq_one.mp one
    exact nz i (by simpa [e] using eq)
  · obtain ⟨i,j,ij,e⟩ := card_eq_two.mp two
    rw [e,sum_pair ij] at eq
    exact ij (inj (add_right_cancel (eq.trans (ZModModule.add_self (v j)).symm)))
end Green51FiveColumns

#print axioms Green51FiveColumns.relation_weight
