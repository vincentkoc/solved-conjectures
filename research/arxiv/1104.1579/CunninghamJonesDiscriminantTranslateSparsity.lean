import CunninghamJonesEvenDiscriminantRelations
import CunninghamJonesSeparatedTranslateCounts

/-! Two disjoint translated odd relations would multiply to an even relation.
Consequently the exceptional odd exponents have zero density uniformly in the interval. -/
namespace CunninghamChain.JonesDiscriminantRank
open Finset Filter
open scoped Classical
noncomputable section

def badStarts (n : ℕ) (A : Finset ℕ) : Set ℕ :=
  {j | ∃ B ⊆ A, B.Nonempty ∧ IsSquare (∏ k ∈ B,actualDisc n (2*j+1) k)}

theorem no_separated_bad_starts {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    spaced (badStarts n A) (A.sup id+1) := by
  intro M
  let W := range (A.sup id+M+1)
  have g : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    (show StrictMono (fun j : ℕ => 2*j+1) from fun i j lt => by change 2*i+1<2*j+1;omega).tendsto_atTop
  filter_upwards [g.eventually (even_subbanks hn W)] with j free
  have o : Odd (2*j+1) := ⟨j,rfl⟩
  rintro ⟨B,bA,bne,bs⟩ d gd md ⟨C,cA,cne,cs⟩
  let S := C.image (fun i => d+i)
  have inj : Function.Injective (fun i : ℕ => d+i) := fun _ _ h => Nat.add_left_cancel h
  have bmax (i : ℕ) (h : i∈B) : i≤A.sup id := Finset.le_sup (f:=id) (bA h)
  have cmax (i : ℕ) (h : i∈C) : i≤A.sup id := Finset.le_sup (f:=id) (cA h)
  have bW : B⊆W := fun i hi => mem_range.mpr (by have := bmax i hi;omega)
  have sW : S⊆W := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := cmax k hk;omega)
  have sn : S.Nonempty := cne.image _
  have same (k : ℕ) : actualDisc n (2*j+1) (d+k)=actualDisc n (2*(j+d)+1) k := by
    unfold actualDisc
    congr 3;omega
  have sq : IsSquare (∏ k ∈ S,actualDisc n (2*j+1) k) := by
    rw [show S=C.image (fun i => d+i) from rfl,prod_image (fun _ _ _ _ eq => inj eq)]
    simpa only [same] using cs
  have bo : Odd B.card := Nat.not_even_iff_odd.mp (fun e => free o B bW bne e bs)
  have so : Odd S.card := Nat.not_even_iff_odd.mp (fun e => free o S sW sn e sq)
  have dis : Disjoint B S := by
    apply disjoint_left.mpr
    intro i hi si
    obtain ⟨k,_,rfl⟩ := mem_image.mp si
    have := bmax _ hi
    omega
  have ev : Even (B ∪ S).card := by rw [card_union_of_disjoint dis];exact bo.add_odd so
  apply free o (B∪S) (union_subset bW sW) (bne.mono (subset_union_left)) ev
  rw [prod_union dis]
  exact bs.mul sq

theorem uniform_independent_discriminants {n : ℕ} (hn : 1<n) (A : Finset ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ L : ℕ, ∀ N≥L, ∀ a, ((hits (badStarts n A) a N).card:ℝ)/N<ε :=
  uniform_sparse (no_separated_bad_starts hn A) ep

#print axioms no_separated_bad_starts
#print axioms uniform_independent_discriminants
end
end CunninghamChain.JonesDiscriminantRank
