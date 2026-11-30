import Erdos478ReciprocalPairCapacity
import Erdos478PencilPairCapacity

/-! Split a projective-line pullback into its affine or reciprocal part and its possible pole fiber. -/
namespace Erdos478.ProjectiveErasures
open Finset QuadraticPencils
open scoped Pointwise Classical
noncomputable section

def MatrixCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  ∃ (a b c d : ZMod p) (C : Finset (ZMod p)),a*d-b*c≠0 ∧ (C+C).card≤K*C.card ∧
    C.card^(2*m+1)≤p^m ∧ ∀ j∈W,c*(j:ZMod p)+d=0 ∨ ∃ z∈C,z*(c*j+d)=a*j+b

theorem matrix_carrier_decomposition {p K m : ℕ} [Fact p.Prime] (kp : 0<K)
    {W : Finset ℕ} (h : MatrixCarrier p K m W) :
    PencilCarrier p K m W ∨ ∃ U V : Finset ℕ,W⊆U∪V ∧ PencilCarrier p K m U ∧ ReciprocalCarrier p K m V := by
  obtain ⟨a,b,c,d,C,det,dbl,size,contains⟩ := h
  by_cases zero : c=0
  · subst c
    simp only [mul_zero,sub_zero,mul_ne_zero_iff] at det
    refine Or.inl ⟨0,a/d,b/d,C,Or.inr (div_ne_zero det.1 det.2),dbl,size,?_⟩
    intro j hj
    obtain ⟨z,hz,eq⟩ := (contains j hj).resolve_left (by simpa using det.2)
    have value : a/d*(j:ZMod p)+b/d=z := by
      simp only [zero_mul,zero_add] at eq
      field_simp [det.2]
      linear_combination -eq
    simpa only [zero_mul,zero_add,value] using hz
  let U := W.filter fun j : ℕ => c*(j:ZMod p)+d=0
  let V := W.filter fun j : ℕ => c*(j:ZMod p)+d≠0
  refine Or.inr ⟨U,V,?_,?_,?_⟩
  · intro j hj
    by_cases e : c*(j:ZMod p)+d=0
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
  · refine ⟨0,1,0,{(-d)/c},Or.inr one_ne_zero,?_,?_,?_⟩
    · simpa using (show 1≤K by omega)
    · simpa using (show 1≤p^m from Nat.succ_le_of_lt (pow_pos (Fact.out : p.Prime).pos m))
    · intro j hj
      have e := (mem_filter.mp hj).2
      simp only [zero_mul,one_mul,zero_add,add_zero,mem_singleton]
      apply (eq_div_iff zero).mpr
      linear_combination e
  · refine ⟨(b*c-a*d)/c^2,d/c,a/c,C,div_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp det)))
      (pow_ne_zero _ zero),dbl,size,?_⟩
    intro j hj
    obtain ⟨hw,nz⟩ := mem_filter.mp hj
    obtain ⟨z,hz,eq⟩ := (contains j hw).resolve_left nz
    refine ⟨?_,z-a/c,?_,by simpa using hz⟩
    · intro e
      apply nz
      field_simp [zero] at e
      linear_combination e
    · field_simp [zero]
      linear_combination c*eq

#print axioms matrix_carrier_decomposition
end
end Erdos478.ProjectiveErasures
