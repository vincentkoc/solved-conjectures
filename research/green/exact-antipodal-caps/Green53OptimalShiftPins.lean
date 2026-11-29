import Green53SplitRemainderTargets

/-! # Pins attaining the exact two-endpoint Hamming radius -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem optimal_pins {n : ℕ} (c y : Cube n) :
    ∃ u : Cube n, ∀ x : Cube n,
    (∀ j∈baseline n ∪ remainder_sites y,pair_shear n x j=u j) →
    (n+(zeros y).card)/2≤hammingDist x c ∧ (n+(zeros y).card)/2≤hammingDist (x+y) c := by
  classical
  obtain ⟨v,A,B,hA,hB,sA,sB,dA,dB⟩ := fixed_targets y c
  let u (j : Fin n) := if j∈remainder_sites y then pair_shear n v j
    else c j+c ⟨j.val-1,by omega⟩+1
  refine ⟨u,fun x pins => ?_⟩
  have fixed := pin_recovery x v y (fun j hj => by simpa [u,hj] using pins j (mem_union_right _ hj))
  have hit (k : Fin (n/2)) (hk : k∈flipped_pairs y) :
      (x (first_slot k)≠c (first_slot k) ∨ x (second_slot k)≠c (second_slot k)) ∧
      ((x+y) (first_slot k)≠c (first_slot k) ∨ (x+y) (second_slot k)≠c (second_slot k)) := by
    have mem : second_slot k∈paired_sites y := mem_union_right _ (mem_image.mpr ⟨k,hk,rfl⟩)
    have out : second_slot k∉remainder_sites y := fun h => (mem_compl.mp h) mem
    have h := pins (second_slot k) (mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
    have prev : (⟨(second_slot k).val-1,by have := (second_slot k).isLt; omega⟩:Fin n)=first_slot k := by
      apply Fin.ext; dsimp [second_slot,first_slot]
    simp only [u,if_neg out,prev,shear_second] at h
    obtain ⟨hf,hs⟩ := (mem_filter.mp hk).2
    simp only [Pi.add_apply,hf,hs]
    exact (show ∀ a b d e:ZMod 2,b+a=e+d+1 →
      (a≠d ∨ b≠e) ∧ (a+1≠d ∨ b+1≠e) from by decide) _ _ _ _ h
  exact ⟨sA.trans (distance_parts y x c A hA (fun j hj => (fixed j (hA hj)) ▸ dA j hj)
    (fun k hk => (hit k hk).1)),
    sB.trans (distance_parts y (x+y) c B hB (fun j hj => by
      change x j+y j≠c j
      rw [fixed j (hB hj)]
      exact dB j hj) (fun k hk => (hit k hk).2))⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.optimal_pins
