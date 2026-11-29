import Mathlib

/-! # Weighted antipodal layer pairs at an even forbidden distance -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

def totalWeight (w : ℕ→ℕ) (S : Finset ℕ) := ∑ i∈S,w i

theorem duplicate_budget (w : ℕ→ℕ) {s t : ℕ} (L H : Finset ℕ)
    (left : L⊆range s) (right : H⊆range s)
    (large : ∀ i∈L∩H, i+s>t → 2*i<t)
    (absent : ∀ i∈L∩H, i+s>t → t-i∉L∪H)
    (mono : ∀ i<s, ∀ j<s, i≤j → w i≤w j) :
    totalWeight w (L∩H) ≤ totalWeight w (range (min s (t+1-s)))+
      totalWeight w (range s \ (L∪H)) := by
  let U := L∩H
  let charge := U.filter (fun i => t < i+s)
  let free := U.filter (fun i => ¬t < i+s)
  have lim {i} (hi : i∈U) : i<s := mem_range.mp (left (mem_inter.mp hi).1)
  have sub : free ⊆ range (min s (t+1-s)) := by
    intro i h
    obtain ⟨hit,no⟩ := mem_filter.mp h
    have si := lim hit
    apply mem_range.mpr
    omega
  have image : charge.image (fun i => t-i) ⊆ range s \ (L∪H) := by
    intro j hj
    obtain ⟨i,mem,rfl⟩ := mem_image.mp hj
    obtain ⟨h,gt⟩ := mem_filter.mp mem
    have si := lim h
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),absent i h gt⟩
  have inj : Set.InjOn (fun i : ℕ => t-i) charge := by
    intro i hi j hj eq
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    have u := large i a b
    have v := large j c d
    change t-i=t-j at eq
    omega
  have pay : totalWeight w charge ≤ totalWeight w (range s \ (L∪H)) := by
    calc
      _ ≤ ∑ i∈charge, w (t-i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨h,gt⟩ := mem_filter.mp hi
        have doubled := large i h gt
        exact mono i (lim h) (t-i) (by omega) (by omega)
      _ = totalWeight w (charge.image (fun i => t-i)) := (sum_image (fun _ h _ h' e => inj h h' e)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg image (fun _ _ _ => Nat.zero_le _)
  have keep : totalWeight w free≤totalWeight w (range (min s (t+1-s))) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have eq := sum_filter_add_sum_filter_not (s:=U) (p:=fun i => t < i+s) (f:=w)
  change totalWeight w charge+totalWeight w free=totalWeight w U at eq
  change totalWeight w U≤_
  omega

theorem folded_upper (w : ℕ→ℕ) {s t : ℕ} (L H : Finset ℕ)
    (left : L⊆range s) (right : H⊆range s)
    (large : ∀ i∈L∩H, i+s>t → 2*i<t)
    (absent : ∀ i∈L∩H, i+s>t → t-i∉L∪H)
    (mono : ∀ i<s, ∀ j<s, i≤j → w i≤w j) :
    totalWeight w L+totalWeight w H ≤ totalWeight w (range s)+
      totalWeight w (range (min s (t+1-s))) := by
  have pay := duplicate_budget w L H left right large absent mono
  have eq := sum_union_inter (s₁:=L) (s₂:=H) (f:=w)
  have rest := sum_sdiff (f:=w) (union_subset left right)
  unfold totalWeight at *
  omega

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.totalWeight
#print axioms Green51SymmetricLayers.duplicate_budget
#print axioms Green51SymmetricLayers.folded_upper
