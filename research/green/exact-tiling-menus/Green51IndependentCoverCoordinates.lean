import Green51CoordinateCoverFamilies

/-! # Exact enumeration of the samples covered by a coordinate subgroup -/

open scoped Pointwise

open Finset Function
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable (X : Type*) [Fintype X] [DecidableEq X]

noncomputable def bad_columns (b : ℕ) : Finset (Fin b → X) := univ.filter (fun v => ¬Surjective v)

theorem bad_column_count {b : ℕ} (sz : Fintype.card X=b) :
    (bad_columns X b).card=b^b-b.factorial := by
  have eq : orderings b (univ : Finset X)=univ.filter (fun v : Fin b → X => Surjective v) := by
    ext v
    simp only [orderings,mem_filter,mem_univ,true_and]
    constructor
    · intro h x
      obtain ⟨y,_,hy⟩ := mem_image.mp (show x∈sample_image v by rw [h];exact mem_univ _)
      exact ⟨y,hy⟩
    · intro h;exact image_univ_of_surjective h
  have orig := orderings_count (univ : Finset X) (by simpa using sz : (univ : Finset X).card=b)
  rw [eq] at orig
  have total := card_filter_add_card_filter_not (s:=(univ : Finset (Fin b → X))) (p:=Surjective)
  change _+(bad_columns X b).card=_ at total
  rw [orig,card_univ,Fintype.card_fun,Fintype.card_fin,sz] at total
  omega

def transpose_array (b L : ℕ) : (Fin b → Fin L → X) ≃ (Fin L → Fin b → X) where
  toFun v i j := v j i
  invFun w j i := w i j
  left_inv _ := rfl
  right_inv _ := rfl

theorem bad_array_count (b L : ℕ) :
    (univ.filter (fun v : Fin b → Fin L → X => ¬∃ i,Surjective (fun j => v j i))).card=(bad_columns X b).card^L := by
  classical
  let E := transpose_array X b L
  have eq : univ.filter (fun v : Fin b → Fin L → X => ¬∃ i,Surjective (fun j => v j i))=
      (Fintype.piFinset (fun _ : Fin L => bad_columns X b)).map E.symm.toEmbedding := by
    ext v
    simp only [mem_filter,mem_univ,true_and,not_exists,mem_map]
    constructor
    · intro h
      exact ⟨E v,Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _,h i⟩),E.symm_apply_apply v⟩
    · rintro ⟨w,hw,rfl⟩ i
      exact (mem_filter.mp ((Fintype.mem_piFinset.mp hw) i)).2
  rw [eq,card_map,Fintype.card_piFinset_const]

theorem exact_count [AddGroup X] {b L : ℕ} (sz : Fintype.card X=b) :
    (covers (coordinate_menu X L) b).card*b.factorial+(b^b-b.factorial)^L=(b^b)^L := by
  classical
  let F := covers (coordinate_menu X L) b
  have counted := ordered_event F (fun B mem => (mem_powersetCard.mp (mem_filter.mp mem).1).2)
  have eq : univ.filter (fun v : Fin b → Fin L → X => sample_image v∈F)=
      univ.filter (fun v : Fin b → Fin L → X => ∃ i,Surjective (fun j => v j i)) := by
    ext v;simp only [mem_filter,mem_univ,true_and];exact word_cover X sz v
  rw [eq] at counted
  have h := card_filter_add_card_filter_not (s:=(univ : Finset (Fin b → Fin L → X)))
    (p:=fun v => ∃ i,Surjective (fun j => v j i))
  rw [counted,bad_array_count,bad_column_count X sz,card_univ,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,sz,←pow_mul,mul_comm L b,pow_mul] at h
  exact h

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.bad_columns
#print axioms Green51ExactTilingMenus.bad_column_count
#print axioms Green51ExactTilingMenus.transpose_array
#print axioms Green51ExactTilingMenus.bad_array_count
#print axioms Green51ExactTilingMenus.exact_count
