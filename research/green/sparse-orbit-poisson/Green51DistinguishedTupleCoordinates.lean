import Green51SparsePairExtensions

/-! # Separating two selected coordinates of a binary pattern -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51SparseOrbitCounts

variable {ι V : Type*} [Fintype ι] [AddCommGroup V]

noncomputable def remaining (i j : ι) : Finset ι := (univ.erase i).erase j

theorem remaining_card {i j : ι} (ne : i≠j) :
    (remaining i j).card+2=Fintype.card ι := by
  classical
  have h₁ := card_erase_add_one (s:=univ) (mem_univ i)
  have h₂ := card_erase_add_one (s:=univ.erase i) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
  rw [card_univ] at h₁
  unfold remaining
  omega

noncomputable def splitKeys (i j : ι) (x : ι → V) : (remaining i j → V)×(V×V) :=
  (fun z => x z.1,x i,x j)

theorem split_injective (i j : ι) : Function.Injective (splitKeys (V:=V) i j) := by
  intro x y h
  funext k
  by_cases a : k=i
  · subst k
    exact congrArg (fun z => z.2.1) h
  by_cases b : k=j
  · subst k
    exact congrArg (fun z => z.2.2) h
  exact congrFun (congrArg Prod.fst h) ⟨k,mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,mem_univ k⟩⟩⟩

noncomputable def outsideSum (S : Finset ι) (i j : ι) (g : remaining i j → V) : V :=
  ∑ k : (S.erase i).erase j,g ⟨k.1,mem_erase.mpr ⟨(mem_erase.mp k.2).1,
    mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp k.2).2).1,mem_univ _⟩⟩⟩

theorem sum_split (S : Finset ι) {i j : ι} (hi : i∈S) (hj : j∈S) (ne : i≠j)
    (x : ι → V) : x i+x j+outsideSum S i j (splitKeys i j x).1=∑ k∈S,x k := by
  classical
  have hv : j∈S.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have sumEq : outsideSum S i j (splitKeys i j x).1=∑ k∈(S.erase i).erase j,x k :=
    sum_attach _ x
  rw [sumEq]
  calc
    _ = ((∑ k∈(S.erase i).erase j,x k)+x j)+x i := by abel
    _ = _ := by rw [sum_erase_add _ _ hv,sum_erase_add _ _ hi]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.remaining
#print axioms Green51SparseOrbitCounts.remaining_card
#print axioms Green51SparseOrbitCounts.splitKeys
#print axioms Green51SparseOrbitCounts.split_injective
#print axioms Green51SparseOrbitCounts.outsideSum
#print axioms Green51SparseOrbitCounts.sum_split
