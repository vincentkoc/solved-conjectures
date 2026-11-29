import Green51ComplementaryLayerEdges
import Green51BinomialLayerSlack

/-! # Charging repeated weight classes to absent classes -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green51SymmetricLayers
open scoped BigOperators Classical

theorem shift_cost (w : ℕ → ℕ) {D O : Finset ℕ} (a : ℕ) (toO : ∀ i ∈ D, i+a ∈ O) :
    (∑ i ∈ D, w (i+a)) ≤ totalWeight w O := by
  have inj : Set.InjOn (fun i : ℕ => i+a) D := fun _ _ _ _ h => Nat.add_right_cancel h
  have sub : D.image (· + a) ⊆ O := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact toO i hi
  calc
    _ = totalWeight w (D.image (· + a)) := (sum_image (fun _ hi _ hj h => inj hi hj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem special_sum (w : ℕ → ℕ) {D : Finset ℕ} {i e : ℕ} (hit : i ∈ D)
    (rise : ∀ j ∈ D, w j ≤ w (j+1)) (extra : w i+e ≤ w (i+1)) :
    totalWeight w D + e ≤ ∑ j ∈ D, w (j+1) := by
  have lo := sum_le_sum (s:=D.erase i) (fun j h => rise j (mem_of_mem_erase h))
  have a := D.sum_erase_add w hit
  have b := D.sum_erase_add (fun j => w (j+1)) hit
  unfold totalWeight
  omega

theorem charge_total {n s : ℕ} {L H : Finset ℕ} (low : L ⊆ range (s+1)) (high : H ⊆ range (s+1))
    (pay : totalWeight (n.choose ·) (L ∩ H) ≤ totalWeight (n.choose ·) (range (s+1) \ (L ∪ H))) :
    totalWeight (n.choose ·) L + totalWeight (n.choose ·) H ≤ ballSum n (s+1) := by
  have union := union_subset low high
  have split := sum_sdiff (f:=fun x => n.choose x) union
  have eq := sum_union_inter (s₁:=L) (s₂:=H) (f:=fun x => n.choose x)
  calc
    _ = totalWeight n.choose (L ∪ H) + totalWeight n.choose (L ∩ H) := eq.symm
    _ ≤ totalWeight n.choose (L ∪ H) + totalWeight n.choose (range (s+1) \ (L ∪ H)) :=
      Nat.add_le_add_left pay _
    _ = _ := (Nat.add_comm _ _).trans split

end Green51RadialBoundary

#print axioms Green51RadialBoundary.shift_cost
#print axioms Green51RadialBoundary.special_sum
#print axioms Green51RadialBoundary.charge_total
