import Erdos722AffineAnchorTranslations

/-! # Binary barycentric coordinates for the affine basis of a cube -/

namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

def mark : Option (Fin d) → Cube d
  | none => 0
  | some j => Pi.basisFun (ZMod 2) (Fin d) j

def bit : Option (Fin d) → Cube d → ZMod 2
  | none, x => 1 + ∑ j, x j
  | some j, x => x j

theorem bit_mark (i j : Option (Fin d)) : bit i (mark j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [bit,mark,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  decide

theorem bit_triple (i : Option (Fin d)) (x y z : Cube d) :
    bit i (x+y+z)=bit i x+bit i y+bit i z := by
  cases i with
  | some j => rfl
  | none =>
    simp only [bit,Pi.add_apply,sum_add_distrib]
    exact (show ∀ a b c : ZMod 2, 1+(a+b+c)=1+a+(1+b)+(1+c) by decide) _ _ _

theorem some_active (x : Cube d) : ∃ i, bit i x=1 := by
  by_contra! h
  have zeros (j : Fin d) : x j=0 := by
    have hj := h (some j)
    exact ((show ∀ a : ZMod 2, a≠1 → a=0 by decide) _ hj)
  exact h none (by simp [bit,zeros])

theorem marks_cover (x : Cube d) (hx : x∈affineBasisMarks d) : ∃ i, mark i=x := by
  rcases mem_insert.mp hx with rfl|h
  · exact ⟨none,rfl⟩
  · obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨some i,e⟩

theorem third_index (hd : 2≤d) (i j : Option (Fin d)) : ∃ k, i≠k ∧ j≠k := by
  let e := finSuccEquiv d
  obtain ⟨k,ki,kj⟩ := Fin.exists_ne_and_ne_of_two_lt (e.symm i) (e.symm j) (by omega)
  exact ⟨e k,fun h => ki (e.symm_apply_eq.mpr h).symm,fun h => kj (e.symm_apply_eq.mpr h).symm⟩

private theorem at_three {i j k : Option (Fin d)} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let x := mark i+mark j+mark k
    bit i x=1 ∧ bit j x=1 ∧ bit k x=1 := by
  simp [bit_triple,bit_mark,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]

theorem common_pair (hd : 2≤d) (i j : Option (Fin d)) :
    ∃ x, bit i x=1 ∧ bit j x=1 := by
  by_cases h : i=j
  · subst j; exact ⟨mark i,by simp [bit_mark]⟩
  obtain ⟨k,ik,jk⟩ := third_index hd i j
  exact ⟨_,(at_three h ik jk).1,(at_three h ik jk).2.1⟩

theorem common_triple (hd : 2≤d) (i j k : Option (Fin d)) :
    ∃ x, bit i x=1 ∧ bit j x=1 ∧ bit k x=1 := by
  by_cases ij : i=j
  · subst j; obtain ⟨x,hi,hk⟩ := common_pair hd i k; exact ⟨x,hi,hi,hk⟩
  by_cases ik : i=k
  · subst k; obtain ⟨x,hi,hj⟩ := common_pair hd i j; exact ⟨x,hi,hj,hi⟩
  by_cases jk : j=k
  · subst k; obtain ⟨x,hi,hj⟩ := common_pair hd i j; exact ⟨x,hi,hj,hj⟩
  exact ⟨_,at_three ij ik jk⟩

#print axioms third_index
#print axioms common_pair
#print axioms common_triple
#print axioms bit_mark
#print axioms bit_triple
#print axioms some_active
#print axioms marks_cover
end
end Erdos722.MaximalMotions
