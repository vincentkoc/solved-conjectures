import Green51MinimumResilientSubbasis

/-! # A counting upper bound for disjoint subbases with the same flat -/

open scoped Pointwise

open Finset Green50Downsets Green51SparseReliability Module
open scoped Classical Pointwise
namespace Green51ColouredSubbases

def packed {n : ℕ} (A : Finset (Cube n)) (b L t : ℕ) : Prop :=
  ∃ S : AffineSubspace (ZMod 2) (Cube n),(S:Set (Cube n)).Nonempty ∧
    n ≤ finrank (ZMod 2) S.direction+b ∧ ∃ C : Fin L → Finset (Cube n),
    univ.biUnion C=A ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    ∀ i,survives (C i) (S:Set (Cube n)).toFinset t

theorem packing_bound {n b L t : ℕ} {A : Finset (Cube n)} (hb : b<n) (ok : packed A b L t) :
    L^2*((2*t+2)*2^(n-b)) ≤ A.card^2 := by
  classical
  obtain ⟨S,live,dim,C,full,dis,stable⟩ := ok
  by_cases lz : L=0
  · simp [lz]
  have nz : (univ:Finset (Fin L)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero lz⟩,mem_univ _⟩
  obtain ⟨a,_,least⟩ := (univ:Finset (Fin L)).exists_min_image (fun i => (C i).card) nz
  have cover : eligible (C a) b t (C a).card := ⟨C a,Subset.rfl,rfl,S,live,dim,stable a⟩
  have need := lower_cost hb cover
  have all : ∑ i,(C i).card=A.card := by
    rw [←full,card_biUnion]
    intro i _ j _ ne;exact dis ne
  have size : L*(C a).card ≤ A.card := by
    have cmp := sum_le_sum (s:=univ) (fun i (_:i∈univ) => least i (mem_univ i))
    calc L*(C a).card = ∑ _i : Fin L,(C a).card := by simp
         _ ≤ ∑ i,(C i).card := cmp
         _ = A.card := all
  calc _ ≤ L^2*(C a).card^2 := Nat.mul_le_mul_left _ need
       _ = (L*(C a).card)^2 := (mul_pow ..).symm
       _ ≤ A.card^2 := Nat.pow_le_pow_left size 2

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.packed
#print axioms Green51ColouredSubbases.packing_bound
