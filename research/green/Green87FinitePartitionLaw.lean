import Green87PermutationPartitionMass
import Green87InvariantSubpartitions

/-! A finite partition sum for a permutation event. The canonical Green
observable is the event that the partition contains a submultiset of sum k. -/

namespace Green87FinitePartitionLaw

open Finset Equiv Green87PermutationPartitionMass Green87InvariantSubpartitions

noncomputable def shapeOf {n : ℕ} (σ : Perm (Fin n)) : n.Partition :=
  ⟨σ.partition.parts,σ.partition.parts_pos,by simpa using σ.partition.parts_sum⟩

noncomputable def allowed (n : ℕ) (P : Multiset ℕ → Prop) : Finset n.Partition :=
  open Classical in univ.filter (fun s => P s.parts)

noncomputable def law (n : ℕ) (P : Multiset ℕ → Prop) : ℝ :=
  ∑ s∈allowed n P,weight s.parts

theorem finite_law (n : ℕ) (P : Multiset ℕ → Prop) :
    law n P=(Nat.card {σ : Perm (Fin n) // P σ.partition.parts}:ℝ)/(n.factorial:ℝ) := by
  classical
  let S := univ.filter (fun σ : Perm (Fin n) => P σ.partition.parts)
  have maps (σ) (h : σ ∈ S) : shapeOf σ ∈ allowed n P := by
    simpa [allowed,shapeOf,S] using h
  have fiber (s) (hs : s ∈ allowed n P) :
      (S.filter fun σ => shapeOf σ=s).card=classSize s := by
    have yes : P s.parts := (mem_filter.mp hs).2
    unfold classSize
    congr 1
    ext σ
    simp only [S,mem_filter,mem_univ,true_and,Nat.Partition.ext_iff]
    change (P σ.partition.parts ∧ σ.partition.parts=s.parts) ↔ σ.partition.parts=s.parts
    grind
  have size := card_eq_sum_card_fiberwise (show (S:Set (Perm (Fin n))).MapsTo shapeOf (allowed n P) from fun _ h => maps _ h)
  have norm : Nat.card {σ : Perm (Fin n) // P σ.partition.parts}=S.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [norm,size,Nat.cast_sum,Finset.sum_div]
  unfold law
  apply sum_congr rfl
  intro s hs
  rw [fiber s hs,mass]

theorem total (n : ℕ) : law n (fun _ => True)=1 := by
  rw [finite_law]
  classical
  have eq : Nat.card {σ : Perm (Fin n) // True}=n.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [Fintype.card_perm]
  rw [eq]
  exact div_self (by positivity)

theorem probability (n k : ℕ) :
    Green87.i n k=law n (fun m => ∃ T ≤ m, T.sum=k) := by
  classical
  have den : Nat.card (Perm (Fin n))=n.factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  have num := Nat.card_congr (Equiv.subtypeEquivRight fun σ : Perm (Fin n) => fixes_iff (k:=k) σ)
  rw [finite_law,Green87.i,den,num]

end Green87FinitePartitionLaw

#print axioms Green87FinitePartitionLaw.shapeOf
#print axioms Green87FinitePartitionLaw.allowed
#print axioms Green87FinitePartitionLaw.law
#print axioms Green87FinitePartitionLaw.finite_law
#print axioms Green87FinitePartitionLaw.total
#print axioms Green87FinitePartitionLaw.probability
