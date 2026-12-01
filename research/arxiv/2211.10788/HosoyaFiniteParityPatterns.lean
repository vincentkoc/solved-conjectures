import Mathlib

/-! Equality of parity patterns forces every recorded coordinate to be even on the symmetric difference. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open Finset
open scoped Classical
noncomputable section
variable {ι κ : Type*} [DecidableEq ι]

def parityCode (J : Finset κ) (w : κ → ι → ℕ) (T : Finset ι) :=
  J.filter (fun j => Odd (∑ i ∈ T,w j i))

def diffSites (T S : Finset ι) := (T \ S) ∪ (S \ T)

theorem diffSites_nonempty {T S : Finset ι} (ne : T≠S) : (diffSites T S).Nonempty := by
  by_contra no
  apply ne
  ext i
  constructor
  · intro hi
    by_contra out
    exact no ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,out⟩)⟩
  · intro hi
    by_contra out
    exact no ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,out⟩)⟩

theorem diffSites_subset {A T S : Finset ι} (t : T⊆A) (s : S⊆A) : diffSites T S ⊆ A :=
  union_subset (sdiff_subset.trans t) (sdiff_subset.trans s)

theorem even_diff_of_code {J : Finset κ} {w : κ → ι → ℕ} {T S : Finset ι}
    (same : parityCode J w T=parityCode J w S) {j : κ} (hj : j∈J) :
    Even (∑ i ∈ diffSites T S,w j i) := by
  have mem : j∈parityCode J w T ↔ j∈parityCode J w S := by rw [same]
  simp only [parityCode,mem_filter,hj,true_and,Nat.odd_iff] at mem
  have tc := sum_inter_add_sum_sdiff T S (w j)
  have sc := sum_inter_add_sum_sdiff S T (w j)
  rw [inter_comm S T] at sc
  have dis : Disjoint (T \ S) (S \ T) := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
  rw [diffSites,sum_union dis,Nat.even_iff]
  omega

#print axioms even_diff_of_code
end
end Arxiv.«2211.10788».HosoyaMixedRank
