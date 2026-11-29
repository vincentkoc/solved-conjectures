import Green51RetractionKernel

/-! # Extending a four-colouring across a small cut -/

open Finset Green53ParityThreshold
open scoped Classical
namespace Green51CriticalColours
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
abbrev Pair := F × F
def Colourable (D : Finset G) : Prop := ∃ L : G →ₗ[F] Pair, ∀ x ∈ D, L x ≠ 0

omit [DecidableEq G] in
theorem small_cut (D : Finset G) (l : G →ₗ[F] F)
    (few : (D.filter (fun x => l x = 1)).card < 4)
    (inside : Colourable (D.filter (fun x => l x = 0))) : Colourable D := by
  classical
  obtain ⟨L,hL⟩ := inside
  let T := (D.filter (fun x => l x = 1)).image L
  have ht : T.card < Fintype.card Pair := (card_image_le.trans_lt few).trans_le (by decide)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card (s:=T) (t:=univ) (by simpa using ht)
  refine ⟨L + l.smulRight y, ?_⟩
  intro x hx h
  have bit : l x=0 ∨ l x=1 := (show ∀ a:F, a=0 ∨ a=1 by decide) _
  rcases bit with z|o
  · apply hL x (mem_filter.mpr ⟨hx,z⟩)
    simpa [LinearMap.add_apply,LinearMap.smulRight_apply,z] using h
  · have val : L x+y=0 := by simpa [LinearMap.add_apply,LinearMap.smulRight_apply,o] using h
    have same : L x=y := by
      have neg : -y=y := by
        ext <;> exact (show ∀ a:F, -a=a by decide) _
      exact (eq_neg_of_add_eq_zero_left val).trans neg
    exact hy (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,o⟩,same⟩)
end Green51CriticalColours

#print axioms Green51CriticalColours.Pair
#print axioms Green51CriticalColours.Colourable
#print axioms Green51CriticalColours.small_cut
