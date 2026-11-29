import Erdos478CentralDeterminantHeights
import Erdos478EndValuationBudget

/-! # Charging the excess over the forced repetitions to nonzero integer determinants -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

def pool (H : ℕ) : Finset Mark := if 2≤H then (univ : Finset (Fin 7)).disjSum (largeMarks H) else ∅
def pairs (H : ℕ) := ((pool H) ×ˢ (pool H)).filter fun z => determinant z.1 z.2≠0
def hits (p H : ℕ) := (pairs H).filter fun z => p∣(determinant z.1 z.2).natAbs
def loss (p H : ℕ) := ideal p H-(images p H).card

theorem mem_pool {x : Mark} {H : ℕ} : x∈pool H ↔ depth x≤H := by
  have low : 2≤depth x := by rcases x with i|⟨b,k⟩;exact le_rfl;cases b <;> simp [depth,baseDepth]
  by_cases hh : 2≤H
  · rw [pool,if_pos hh]
    rcases x with i|⟨b,k⟩
    · simp [depth,hh]
    · exact inr_mem_disjSum.trans (large_mem ..)
  · simp [pool,hh,show ¬depth x≤H by omega]

theorem pool_bound (H : ℕ) : (pool H).card≤5*H := by
  by_cases h : 2≤H
  · rw [pool,if_pos h,card_disjSum,large_count H h]
    simp;omega
  · simp [pool,h]

theorem loss_le_hits {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hh : 2≤H) (fit : H≤middle p) :
    loss p H≤(hits p H).card := by
  have hp : 3<p := by have := double_middle odd;omega
  unfold loss
  rw [image_card odd hh fit,←marks_count p H hh]
  apply (EndWindows.finite_image_loss ..).trans
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨pair,ne,eq⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp pair
  have dx := depth_le hh hx
  have dy := depth_le hh hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_pool.mpr dx,mem_pool.mpr dy⟩,unforced odd hp hx hy ne eq⟩,
    prime_divides odd hp (dx.trans fit) (dy.trans fit) eq⟩

theorem indices_geometry {p H : ℕ} (odd : p%2=1) (hh : 2≤H) (sep : 2*H<middle p) :
    indices p H⊆Ico 1 p ∧ (indices p H).card=4*H+2 := by
  have dp := double_middle odd
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [indices,EndWindows.indices,mem_union,mem_Icc] at hi
    exact mem_Ico.mpr (by omega)
  · have dis : Disjoint (EndWindows.indices p H) (Icc (middle p-H) (middle p+H)) := by
      apply disjoint_left.mpr
      intro i hi w
      simp only [EndWindows.indices,mem_union,mem_Icc] at hi w
      omega
    have dis' : Disjoint (Icc 1 H) (Icc (p-1-H) (p-1)) := by
      apply disjoint_left.mpr
      intro i hi w
      simp only [mem_Icc] at hi w
      omega
    rw [indices,card_union_of_disjoint dis,EndWindows.indices,card_union_of_disjoint dis']
    simp only [Nat.card_Icc];omega

#print axioms loss_le_hits
#print axioms indices_geometry
end
end Erdos478.CentralWindows
