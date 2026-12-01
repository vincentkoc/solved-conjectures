import SolitaryPrefixHeight

/-! Clearing the denominators of a partial Euler product. -/
open Finset
namespace SolitaryNumber.ClubHeight

def scale (S L : Finset ℕ) : ℕ :=
  ∏ v ∈ S, if v ∈ L then v-1 else v

theorem scale_le (S L : Finset ℕ) : scale S L ≤ ∏ v ∈ S, v := by
  apply Finset.prod_le_prod'
  intro i hi
  split_ifs <;> omega

theorem scale_eq (S L : Finset ℕ) (pos : ∀ v ∈ S, 0 < v) :
    (scale S L : ℚ) = (∏ v ∈ S, (v : ℚ))*tailProduct (S ∩ L) := by
  induction S using Finset.induction_on with
  | empty => simp [scale,tailProduct]
  | @insert q S fresh ih =>
    have qp := pos q (mem_insert_self q S)
    have eq := ih (fun v hv => pos v (mem_insert_of_mem hv))
    have hq : (q : ℚ) ≠ 0 := by positivity
    by_cases hm : q ∈ L
    · have ins : insert q S ∩ L=insert q (S ∩ L) := by ext; simp [hm]
      have fr : q ∉ S ∩ L := fun h => fresh (mem_inter.mp h).1
      rw [ins,show scale (insert q S) L=(q-1)*scale S L by simp [scale,fresh,hm],
        Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,eq,prod_insert fresh,
        show tailProduct (insert q (S ∩ L))=(1-(q : ℚ)⁻¹)*tailProduct (S ∩ L) by
          simp [tailProduct,fr]]
      field_simp
    · have ins : insert q S ∩ L = S ∩ L := by ext; simp [hm]
      rw [ins,show scale (insert q S) L=q*scale S L by simp [scale,fresh,hm],
        Nat.cast_mul,eq,prod_insert fresh,mul_assoc]

theorem split_tail (S L : Finset ℕ) :
    tailProduct L = tailProduct (S ∩ L)*tailProduct (L\S) := by
  have h : Disjoint (S ∩ L) (L\S) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hy).2 (mem_inter.mp hx).1
  have eq : S ∩ L ∪ (L\S)=L := by ext; simp; tauto
  unfold tailProduct
  rw [← Finset.prod_union h,eq]

theorem tail_join (S L R : Finset ℕ) (A B : ℕ) (pos : ∀ v ∈ S, 0 < v)
    (h : (A : ℚ)*tailProduct L=(B : ℚ)*tailProduct R) :
    ((A*scale S L : ℕ) : ℚ)*tailProduct (L\S)=
      ((B*scale S R : ℕ) : ℚ)*tailProduct (R\S) := by
  rw [Nat.cast_mul,Nat.cast_mul,scale_eq S L pos,scale_eq S R pos]
  rw [split_tail S L,split_tail S R] at h
  linear_combination (∏ v ∈ S, (v : ℚ))*h

#print axioms SolitaryNumber.ClubHeight.scale_eq
#print axioms SolitaryNumber.ClubHeight.tail_join
end SolitaryNumber.ClubHeight
