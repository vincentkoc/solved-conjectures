import Mathlib

/-! The parity of an ordered sum row is the parity of its diagonal.
The row at a reflection center is the full set. -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def reflectedRow (S : Finset G) (z : G) := S.filter (fun x=>z-x∈S)
def doubleFiber (S : Finset G) (z : G) := S.filter (fun x=>x+x=z)

omit [Fintype G] in
theorem reflection_full (S : Finset G) (c : G) (size : (reflectedRow S c).card=S.card) :
    ∀ x,x∈S ↔ c-x∈S := by
  have all : reflectedRow S c=S := eq_of_subset_of_card_le (filter_subset ..) size.ge
  have one (x) (h:x∈S) : c-x∈S := by
    have h' : x∈reflectedRow S c := by rw [all];exact h
    exact (mem_filter.mp h').2
  exact fun x=>⟨one x,fun h=>by simpa using one (c-x) h⟩

theorem row_parity (S : Finset G) (z : G) : (reflectedRow S z).card%2=(doubleFiber S z).card%2 := by
  let T:=reflectedRow S z
  let e:=Fintype.equivFin G
  let L:=T.filter (fun x=>e x<e (z-x))
  let R:=T.filter (fun x=>e (z-x)<e x)
  let D:=doubleFiber S z
  have diag (x:G) : x=z-x ↔ x+x=z := eq_sub_iff_add_eq
  have eqTest (x:G) : e x=e (z-x) ↔ x+x=z := e.injective.eq_iff.trans (diag x)
  have same : L.card=R.card := by
    let f : G≃G := ⟨fun x=>z-x,fun x=>z-x,fun x=>sub_sub_cancel z x,fun x=>sub_sub_cancel z x⟩
    apply card_equiv f
    intro x
    simp only [L,R,T,reflectedRow,f,Equiv.coe_fn_mk,mem_filter,sub_sub_cancel]
    tauto
  have cover : (L∪R)∪D=T := by
    ext x
    simp only [L,R,D,T,reflectedRow,doubleFiber,mem_union,mem_filter]
    by_cases fix : x+x=z
    · have h: x=z-x := (diag x).mpr fix
      rw [←h]
      simp [fix]
    · have h:= (eqTest x).not.mpr fix
      rcases lt_or_gt_of_ne h with h|h <;> simp [h,fix] <;> tauto
  have sep : Disjoint L R := by
    rw [disjoint_left]
    intro x l r
    exact (not_lt_of_gt (mem_filter.mp l).2) (mem_filter.mp r).2
  have other : Disjoint (L∪R) D := by
    rw [disjoint_left]
    intro x side hd
    have eq := (eqTest x).mpr (mem_filter.mp hd).2
    rcases mem_union.mp side with l|r
    · exact (ne_of_lt (mem_filter.mp l).2) eq
    · exact (ne_of_gt (mem_filter.mp r).2) eq
  have count:=congrArg Finset.card cover
  rw [card_union_of_disjoint other,card_union_of_disjoint sep] at count
  change T.card%2=D.card%2
  omega

theorem row_count_mass (S : Finset G) : ∑ z,(reflectedRow S z).card=S.card^2 := by
  have each (z:G) : (reflectedRow S z).card=∑ x∈S,if z-x∈S then 1 else 0 := by
    simp [reflectedRow]
  simp only [each]
  rw [sum_comm]
  have shifted (x:G) : (∑ z:G,if z-x∈S then 1 else 0)=S.card := by
    calc
      _ = ∑ z:G,if z∈S then (1:ℕ) else 0 := by
        simp only [sub_eq_add_neg]
        exact Equiv.sum_comp (Equiv.addRight (-x)) (fun u:G=>if u∈S then (1:ℕ) else 0)
      _ = _ := by simp
  simp [shifted,sq]

#print axioms reflection_full
#print axioms row_parity
#print axioms row_count_mass
end Green33SupportProfile
