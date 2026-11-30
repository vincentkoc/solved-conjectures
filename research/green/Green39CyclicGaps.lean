import Green39UnrestrictedCoverBound
import Green39BinomialAvoidance

/-! # Cyclic intervals and the gaps following occupied sites -/

open Finset Function Green39UnrestrictedCoverBound
open scoped Classical Pointwise

namespace Green39CyclicGaps

noncomputable def interval (p m : ℕ) [NeZero p] : Finset (ZMod p) :=
  (range m).image fun (j : ℕ) => (j:ZMod p)

theorem occupied_gap {p m : ℕ} [NeZero p] (A : Finset (ZMod p)) (present : A.Nonempty)
    (miss : A+interval p m ≠ univ) :
    ∃ a ∈ A, ∀ j < m, a+((j+1:ℕ):ZMod p) ∉ A := by
  classical
  obtain ⟨x,missing⟩ : ∃ x, x ∉ A+interval p m := by
    by_contra! every
    exact miss (eq_univ_of_forall every)
  let P (i : ℕ) := x-(i:ZMod p) ∈ A
  have ex : ∃ i, P i := by
    obtain ⟨b,hb⟩ := present
    refine ⟨(x-b).val,?_⟩
    simpa only [P,ZMod.natCast_zmod_val,sub_sub_cancel] using hb
  let d := Nat.find ex
  have hd : P d := Nat.find_spec ex
  have md : m ≤ d := by
    by_contra! lt
    exact missing (mem_add.mpr ⟨x-(d:ZMod p),hd,d,mem_image.mpr ⟨d,mem_range.mpr lt,rfl⟩,sub_add_cancel ..⟩)
  refine ⟨x-d,hd,?_⟩
  intro j hj hjA
  have le : j+1 ≤ d := by omega
  have smaller : P (d-(j+1)) := by
    dsimp only [P]
    rw [Nat.cast_sub le,show x-((d:ZMod p)-((j+1:ℕ):ZMod p))=x-d+((j+1:ℕ):ZMod p) by abel]
    exact hjA
  have low := Nat.find_min' ex smaller
  change d ≤ d-(j+1) at low
  omega

theorem triple_card {p : ℕ} [NeZero p] (m : ℕ) :
    ((interval p m+interval p m)-interval p m).card ≤ 3*m := by
  let f (j : ℕ) : ZMod p := (j:ZMod p)-(m:ZMod p)
  let B := (range (3*m)).image f
  have sub : (interval p m+interval p m)-interval p m ⊆ B := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have hl := mem_range.mp hl
    apply (mem_image (f:=f) (s:=range (3*m))).mpr
    refine ⟨i+j+(m-l),mem_range.mpr (by omega),?_⟩
    dsimp only [f]
    simp only [Nat.cast_add,Nat.cast_sub hl.le]
    abel
  exact (card_le_card sub).trans ((card_image_le (f:=f) (s:=range (3*m))).trans (card_range _).le)

#print axioms occupied_gap
#print axioms triple_card

end Green39CyclicGaps
