import Green51FixedSizeDirectionTails
import Green51CommonFlatFailureLower

/-! # An upper bound for losing a prescribed common popular flat -/

open scoped Pointwise

open Finset Module Real Green50Downsets Green51PopularLayers Green51SparseReliability
open scoped Classical Pointwise
namespace Green51PartitionFailure

theorem failure_upper {n L b t : ℕ} (A : Finset (Cube n)) (C : Fin L → Finset A)
    (S : AffineSubspace (ZMod 2) (Cube n)) (live : (S:Set (Cube n)).Nonempty)
    (dim : n ≤ finrank (ZMod 2) S.direction+b) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (sizes : ∀ i,0 < (C i).card ∧ (C i).card < A.card ∧ p ≤ ((C i).card:ℝ)/A.card)
    (rich : ∀ z∈S,s ≤ (representatives A z).card) :
    failure_fraction A C b t ≤ (L:ℝ)*(2:ℝ)^n*(A.card+1:ℝ)*exp ((2*t+1:ℕ)-p^2*s/4) := by
  classical
  let D := (S:Set (Cube n)).toFinset
  let I := (univ : Finset (Fin L)) ×ˢ D
  let P := fun u : Fin L × Cube n => fun g : Equiv.Perm A =>
    (representatives (relabel_cell A g (C u.1)) u.2).card < 2*t+1
  have detect (g : Equiv.Perm A) (loss : ¬joint (fun i => relabel_cell A g (C i)) b t) :
      ∃ u∈I,P u g := by
    by_contra! none
    apply loss
    refine ⟨S,live,dim,?_⟩
    intro i B _ cost z hz
    have high : 2*t+1 ≤ (representatives (relabel_cell A g (C i)) z).card :=
      not_lt.mp (none (i,z) (mem_product.mpr ⟨mem_univ _,hz⟩))
    change (relabel_cell A g (C i)\B).card ≤ t at cost
    have gone := deletion_loss (relabel_cell A g (C i)) B z
    exact (Green51AffineMultiplicity.one_pair B z).mp (by omega)
  have each (u) (hu : u∈I) : perm_fraction A (P u) ≤
      (A.card+1:ℝ)*exp ((2*t+1:ℕ)-p^2*s/4) := by
    have h := sizes u.1
    have weight : p^2*s ≤ (((C u.1).card:ℝ)/A.card)^2*(representatives A u.2).card := by
      gcongr
      · exact h.2.2
      · exact rich u.2 (Set.mem_toFinset.mp (mem_product.mp hu).2)
    exact (cell_tail A (C u.1) (2*t+1) u.2 h.1 h.2.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have cnt : I.card ≤ L*2^n := by
    simpa [I,Cube] using Nat.mul_le_mul_left L (card_le_univ D)
  calc failure_fraction A C b t ≤ perm_fraction A (fun g => ∃ u∈I,P u g) := fraction_mono A detect
       _ ≤ ∑ u∈I,perm_fraction A (P u) := fraction_union A I P
       _ ≤ ∑ _u∈I,((A.card+1:ℝ)*exp ((2*t+1:ℕ)-p^2*s/4)) := sum_le_sum each
       _ = I.card*((A.card+1:ℝ)*exp ((2*t+1:ℕ)-p^2*s/4)) := by simp
       _ ≤ _ := by
         rw [mul_assoc ((L:ℝ)*(2:ℝ)^n)]
         gcongr
         exact_mod_cast cnt

end Green51PartitionFailure

#print axioms Green51PartitionFailure.failure_upper
