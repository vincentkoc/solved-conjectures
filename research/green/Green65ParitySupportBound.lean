import Green65DyadicSquareLifts

/-! When the occupied low residues include both parities, at most three
residues modulo eight can be occupied. -/

open Finset Green65DyadicFreedom Green65DyadicSquareLifts

namespace Green65ParitySupportBound

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem cycle_cases : ∀ T ∈ (range 8).powerset,
    (∀ r ∈ T, (r+1)%8 ∉ T) → T.card ≤ 3 ∨ (∀ r ∈ T, r%2=0) ∨ (∀ r ∈ T,r%2=1) := by decide

def residues (A : Finset ℕ) := A.image (fun x => x%8)

theorem support_cases {n : ℕ} {A : Finset ℕ} (ha : Free (n+4) A) :
    (residues A).card ≤ 3 ∨ (∀ x ∈ A,x%2=0) ∨ (∀ x ∈ A,x%2=1) := by
  let T := residues A
  have included : T ⊆ range 8 := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  have nodge (r : ℕ) (hr : r∈T) : (r+1)%8 ∉ T := by
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨x,hx,hm⟩ := mem_image.mp h
    change x%8=(y%8+1)%8 at hm
    have ne : x ≠ y := by omega
    exact ha _ hx _ hy ne (hit_of_neighbors (n+1) x y hm)
  rcases cycle_cases _ (mem_powerset.mpr included) nodge with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (fun x hx => by have v := h _ (mem_image_of_mem (fun t => t%8) hx); omega))
  · exact Or.inr (Or.inr (fun x hx => by have v := h _ (mem_image_of_mem (fun t => t%8) hx); omega))

end Green65ParitySupportBound
