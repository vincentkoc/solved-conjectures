import Green51ForbiddenWeightPairs
import Green50HammingDensity

/-! # Exactly which pairs of Hamming layers represent a given vector -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green50Downsets Green50Sharp
open scoped Classical Pointwise symmDiff

def vectorOf {n : ℕ} (s : Finset (Fin n)) : Cube n := fun j => if j ∈ s then 1 else 0

theorem support_vector {n : ℕ} (s : Finset (Fin n)) : supp (vectorOf s) = s := by
  ext j
  simp [supp,vectorOf]

theorem vector_support {n : ℕ} (x : Cube n) : vectorOf (supp x) = x := by
  funext j
  rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) (x j) with h|h <;> simp [vectorOf,supp,h]

theorem support_sum {n : ℕ} (x y : Cube n) : supp (x + y) = supp x ∆ supp y := by
  ext j
  have bits : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases bits (x j) with h|h <;> rcases bits (y j) with k|k <;>
    simp [supp,Finset.mem_symmDiff,Pi.add_apply,h,k] <;> decide

theorem realize_pair {n i j : ℕ} (z : Cube n) (ok : Feasible n (supp z).card i j) :
    ∃ x y : Cube n, (supp x).card = i ∧ (supp y).card = j ∧ x + y = z := by
  obtain ⟨a,b,c,eqI,eqJ,eqD,room⟩ := ok
  let T := supp z
  change T.card = a + b at eqD
  obtain ⟨A,atop,ac⟩ := exists_subset_card_eq (s:=T) (show a ≤ T.card by omega)
  let B := T\A
  have bc : B.card = b := by have h := card_sdiff_add_card_eq_card atop; change B.card + A.card = T.card at h; omega
  have outside : c ≤ (Tᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨C,cout,cc⟩ := exists_subset_card_eq outside
  have aC : Disjoint A C := disjoint_left.mpr fun _ ha hc => (mem_compl.mp (cout hc)) (atop ha)
  have bC : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_compl.mp (cout hc)) (mem_sdiff.mp hb).1
  refine ⟨vectorOf (A ∪ C),vectorOf (B ∪ C),by rw [support_vector,card_union_of_disjoint aC,ac,cc,eqI],
    by rw [support_vector,card_union_of_disjoint bC,bc,cc,eqJ],?_⟩
  have inj : Function.Injective (supp (n:=n)) := fun x y eq =>
    (vector_support x).symm.trans ((congrArg vectorOf eq).trans (vector_support y))
  apply inj
  rw [support_sum,support_vector,support_vector]
  change (A ∪ C) ∆ (B ∪ C) = T
  ext u
  have hA : u ∈ A → u ∈ T := fun h => atop h
  have hC : u ∈ C → u ∉ T := fun h => mem_compl.mp (cout h)
  simp only [Finset.mem_symmDiff,mem_union,mem_sdiff,B]
  tauto

theorem pair_feasible {n : ℕ} (x y : Cube n) :
    Feasible n (supp (x + y)).card (supp x).card (supp y).card := by
  let A := supp x
  let B := supp y
  refine ⟨(A\B).card,(B\A).card,(A ∩ B).card,?_,?_,?_,?_⟩
  · exact (card_sdiff_add_card_inter A B).symm
  · simpa [inter_comm] using (card_sdiff_add_card_inter B A).symm
  · rw [support_sum,Finset.symmDiff_def,card_union_of_disjoint]
    exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  · have a := card_sdiff_add_card_inter A B
    have b := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at b
    have u := card_union_add_card_inter A B
    have lim : (A ∪ B).card ≤ n := by simpa using (card_le_univ (A ∪ B))
    omega

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.vectorOf
#print axioms Green51SymmetricLayers.support_vector
#print axioms Green51SymmetricLayers.vector_support
#print axioms Green51SymmetricLayers.support_sum
#print axioms Green51SymmetricLayers.realize_pair
#print axioms Green51SymmetricLayers.pair_feasible
