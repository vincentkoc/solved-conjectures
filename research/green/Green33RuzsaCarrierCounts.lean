import Green33RuzsaDeletedRows

/-! The two graphs meet in at most two points; each graph has at most three
rows outside the uniform character estimate. -/
namespace Green33RuzsaRows
open Finset Polynomial
open scoped Pointwise Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

theorem point_inj : Function.Injective (point : Fˣ → Space F) :=
  fun _ _ h => Units.ext (congrArg Prod.snd h)

theorem base_card : (base F).card=p-1 := by
  rw [base,card_image_of_injective _ point_inj,card_univ,ZMod.card_units]

private def rootsOf (w : Fˣ) (v : F) := univ.filter fun x : F => x^2-v*x+w=0

private theorem rootsOf_le (w : Fˣ) (v : F) : (rootsOf w v).card≤2 := by
  classical
  let f : F[X] := X^2-C v*X+C (w:F)
  have fn : f≠0 := fun h => w.ne_zero (by simpa [f] using congrArg (Polynomial.eval (0:F)) h)
  have sub : rootsOf w v⊆f.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots fn).mpr
    simpa [f,IsRoot] using (mem_filter.mp hx).2
  have deg : f.natDegree≤2 := by unfold f;compute_degree
  exact (card_le_card sub).trans (f.roots.toFinset_card_le.trans ((card_roots' f).trans deg))

theorem overlap (w : Fˣ) (v : F) : (base F∩reflected w v).card≤2 := by
  apply (card_le_card_of_injOn Prod.snd (t:=rootsOf w v) ?_ ?_).trans (rootsOf_le w v)
  · intro z hz
    obtain ⟨hb,hr⟩ := mem_inter.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    obtain ⟨y,_,eq⟩ := mem_image.mp hr
    have sm := congrArg Prod.snd eq
    change v-(y:F)=x at sm
    have pm := congrArg (fun z : Space F => (z.1.toMul:F)) eq
    change ((w/y:Fˣ):F)=(x:F) at pm
    rw [Units.val_div_eq_div_val,div_eq_iff y.ne_zero] at pm
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (x:F)^2-v*x+w=0
    linear_combination pm-(x:F)*sm
  · intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_inter.mp ha).1
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_inter.mp hb).1
    exact congrArg point (Units.ext eq)

private theorem bad_rows (w : Fˣ) (v : F) :
    (univ.filter fun x : Fˣ => (x:F)=v ∨ (x:F)^2-v*x+w=0).card≤3 := by
  apply (card_le_card_of_injOn Units.val (t:=insert v (rootsOf w v)) ?_ Units.val_injective.injOn).trans
    ((card_insert_le ..).trans ?_)
  · intro x hx
    rcases (mem_filter.mp hx).2 with eq|root
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,root⟩))
  · have := rootsOf_le w v
    omega

theorem count_rows (w : Fˣ) (v : F) (A : Finset (Space F)) :
    p-1≤(A∩base F).card+(deleted w v A).card+3 := by
  classical
  let bad := univ.filter fun x : Fˣ => (x:F)=v ∨ (x:F)^2-v*x+w=0
  have fit : base F ⊆ ((A∩base F)∪(deleted w v A).image point)∪bad.image point := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    by_cases hit : point x∈A
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hit,mem_image_of_mem point (mem_univ x)⟩))
    by_cases reg : regular w v x
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem point (mem_filter.mpr ⟨mem_univ _,reg,hit⟩)))
    · apply mem_union_right
      apply mem_image_of_mem
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases e : (x:F)=v
      · exact Or.inl e
      · exact Or.inr (by by_contra z;exact reg ⟨e,z⟩)
  have h := (card_le_card fit).trans (card_union_le ..)
  rw [base_card] at h
  have hi := card_union_le (A∩base F) ((deleted w v A).image point)
  have b := bad_rows w v
  rw [card_image_of_injective _ point_inj] at hi h
  change bad.card≤3 at b
  omega

#print axioms point_inj
#print axioms base_card
#print axioms overlap
#print axioms count_rows
end Green33RuzsaRows
