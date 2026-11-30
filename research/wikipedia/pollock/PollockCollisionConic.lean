import FormalConjectures.Wikipedia.PollocksConjecture

/-! The cubic governing tetrahedral numbers and its collision conic. -/
namespace PollocksConjecture.LocalPairs

open Finset

def cubic {F : Type*} [Ring F] (x : F) := x^3-x

theorem tetrahedral_progression (k : ℕ) :
    tetrahedral (6*k+5)+k+1=36*(k+1)^3 := by
  unfold tetrahedral
  have prod : (6*k+5)*(6*k+5+1)*(6*k+5+2)=6*(36*k^3+108*k^2+107*k+35) := by ring
  rw [prod,Nat.mul_div_cancel_left _ (by decide : 0<6)]
  ring

theorem original_type : (type_of% @PollocksConjecture.pollock_tetrahedral) ↔
    (∀ N : ℕ, ∃ f : Fin 5 → ℕ, N=∑ i, tetrahedral (f i)) := Iff.rfl

variable {F : Type*} [Field F]

def onConic (x y : F) : Prop := x^2+x*y+y^2=1

theorem off_diagonal {x y : F} (ne : x ≠ y) (eq : cubic x=cubic y) : onConic x y := by
  have zero : (x-y)*(x^2+x*y+y^2-1)=0 := by
    unfold cubic at eq
    linear_combination eq
  unfold onConic
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne))

theorem third_root {x y : F} (h : onConic x y) : cubic (-x-y)=cubic x := by
  unfold onConic at h
  unfold cubic
  linear_combination (-2*x-y)*h

theorem diagonal_replacement {x : F} (three : (3:F) ≠ 0) (h : 3*x^2=1) :
    cubic (-2*x)=cubic x ∧ 3*(-2*x)^2≠1 := by
  unfold cubic
  constructor
  · linear_combination -3*x*h
  · intro bad
    apply three
    linear_combination bad-4*h

private theorem slope_parameters {x y : F} (three : (3:F)≠0)
    (off : x≠1) (curve : onConic x y) :
    ∃ u : F, u ≠ -2 ∧
      x=1-(2+u)/(1+u+u^2) ∧ y=u*(x-1) := by
  let u := y/(x-1)
  have dx := sub_ne_zero.mpr off
  have yu : y=u*(x-1) := (div_mul_cancel₀ y dx).symm
  unfold onConic at curve
  rw [yu] at curve
  have zero : (x-1)*((1+u+u^2)*(x-1)+(2+u))=0 := by linear_combination curve
  have eq := (mul_eq_zero.mp zero).resolve_left dx
  have skip : u ≠ -2 := by
    intro h
    rw [h] at eq
    exact (mul_ne_zero three dx) (by linear_combination eq)
  have nz : 1+u+u^2 ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_add] at eq
    apply skip
    linear_combination eq
  refine ⟨u,skip,?_,yu⟩
  field_simp
  linear_combination eq

open scoped Classical in
theorem conic_upper [Fintype F] (three : (3:F)≠0) :
    ((univ : Finset (F × F)).filter (fun z => onConic z.1 z.2)).card ≤ Fintype.card F+1 := by
  classical
  let pt (u : F) : F × F :=
    let x := 1-(2+u)/(1+u+u^2)
    (x,u*(x-1))
  let s := (univ.erase (-2:F)).image pt
  let v : Finset (F×F) := {(1,0),(1,-1)}
  have cover : (univ.filter (fun z : F × F => onConic z.1 z.2)) ⊆ s ∪ v := by
    rintro ⟨x,y⟩ hz
    have curve := (mem_filter.mp hz).2
    by_cases h : x=1
    · subst x
      change 1^2+1*y+y^2=1 at curve
      have prod : y*(y+1)=0 := by linear_combination curve
      apply mem_union_right
      rcases mul_eq_zero.mp prod with h|h
      · simp [v,h]
      · have h' : y=-1 := by linear_combination h
        simp [v,h']
    · obtain ⟨u,ne,xu,yu⟩ := slope_parameters three h curve
      apply mem_union_left
      exact mem_image.mpr ⟨u,mem_erase.mpr ⟨ne,mem_univ _⟩,by dsimp [pt]; rw [← xu,← yu]⟩
  have a : s.card ≤ Fintype.card F-1 := by simpa [s] using
    (card_image_le (s:=univ.erase (-2:F)) (f:=pt))
  have b : v.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have bounds := (card_le_card cover).trans (card_union_le s v)
  have size := Fintype.card_pos (α:=F)
  omega

#print axioms PollocksConjecture.LocalPairs.tetrahedral_progression
#print axioms PollocksConjecture.LocalPairs.original_type
#print axioms PollocksConjecture.LocalPairs.off_diagonal
#print axioms PollocksConjecture.LocalPairs.third_root
#print axioms PollocksConjecture.LocalPairs.diagonal_replacement
#print axioms PollocksConjecture.LocalPairs.conic_upper

end PollocksConjecture.LocalPairs
