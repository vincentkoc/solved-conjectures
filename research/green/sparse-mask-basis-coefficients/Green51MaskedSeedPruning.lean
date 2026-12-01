import Green51SeedPlaneLines

/-! # Forbidden pairs and the lines lost on deletion -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51MaskLift

variable {H K I : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
    [Field K] [DecidableEq K] [Fintype K] [Fintype I] [DecidableEq I]

def badEnds (lab : I → H) (s : I → K) (D : Finset (H × (K × K))) :=
  (D ×ˢ (univ : Finset (I × I))).image fun e =>
    point lab s e.2.1 ((e.1.2.2-s e.2.2*e.1.2.1)/(s e.2.1-s e.2.2))

theorem end_budget (lab : I → H) (s : I → K) (D : Finset (H × (K × K))) :
    (badEnds lab s D).card ≤ D.card*(Fintype.card I)^2 := by
  calc _ ≤ (D ×ˢ (univ : Finset (I × I))).card := card_image_le
       _ = _ := by rw [card_product,card_univ,Fintype.card_prod,pow_two]

theorem first_bad {lab : I → H} {s : I ↪ K} {D : Finset (H × (K × K))}
    {i j : I} (ne : i≠j) {x y : K} (hit : point lab s i x+point lab s j y ∈ D) :
    point lab s i x ∈ badEnds lab s D := by
  refine mem_image.mpr ⟨(point lab s i x+point lab s j y,(i,j)),mem_product.mpr ⟨hit,mem_univ _⟩,?_⟩
  apply congrArg (point lab s i)
  change (s i*x+s j*y-s j*(x+y))/(s i-s j)=x
  apply (div_eq_iff (sub_ne_zero.mpr (fun h => ne (s.injective h)))).mpr
  ring

theorem prune_safe (lab : I → H) (s : I ↪ K) (D : Finset (H × (K × K)))
    (same : ∀ i x y,point lab s i x+point lab s i y ∉ D) :
    let A := system lab s \ badEnds lab s D
    Disjoint (A+A) D := by
  apply disjoint_left.mpr
  intro z hz bad
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
  obtain ⟨⟨j,y⟩,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hb).1
  by_cases ij : i=j
  · subst j;exact same i x y bad
  · exact (mem_sdiff.mp ha).2 (first_bad ij bad)

def origin (lab : I → H) (u : H × (K × K)) (i : I) := u + (lab i,0)

theorem line_through (lab : I → H) (s : I → K) (u : H × (K × K)) (i : I) (y : K) :
    u+point lab s i y=graph (s i) y+origin lab u i := by
  have row : point lab s i y=graph (s i) y+(lab i,0) := by simp [point,graph]
  rw [row,origin];abel

theorem missing_lines (lab : I → H) (s : I ↪ K) (D : Finset (H × (K × K)))
    (cover : ∀ h : H,∃ i j : I,i≠j ∧ lab i+lab j=h) (z : H × (K × K)) :
    let E := badEnds lab s D
    let A := system lab s \ E
    z ∈ A+A ∨ ∃ u ∈ E,∃ i : I,∃ x : K,graph (s i) x+origin lab u i=z := by
  classical
  dsimp only
  have hz : z ∈ system lab s + system lab s := by rw [seed_full lab s cover];exact mem_univ _
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  by_cases ae : a ∈ badEnds lab s D
  · obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp hb
    exact Or.inr ⟨a,ae,i,x,(line_through lab s a i x).symm⟩
  by_cases be : b ∈ badEnds lab s D
  · obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp ha
    exact Or.inr ⟨b,be,i,x,(line_through lab s b i x).symm.trans (add_comm ..)⟩
  exact Or.inl (add_mem_add (mem_sdiff.mpr ⟨ha,ae⟩) (mem_sdiff.mpr ⟨hb,be⟩))

end Green51MaskLift

#print axioms Green51MaskLift.end_budget
#print axioms Green51MaskLift.first_bad
#print axioms Green51MaskLift.prune_safe
#print axioms Green51MaskLift.line_through
#print axioms Green51MaskLift.missing_lines
