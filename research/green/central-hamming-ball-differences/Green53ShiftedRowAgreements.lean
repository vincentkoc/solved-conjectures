import Green53PinnedShiftMoments
import Green53PhysicalHammingRows
import Green53CovectorTransport

/-! # Actual Hamming distances inside irregular pinned row sets -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

def free_row {K n : ℕ} (P : Finset (Fin K × Fin n)) (i : Fin K) :=
  ({i} ×ˢ (univ : Finset (Fin n))) \ P

theorem shift_distance {n : ℕ} (x y c : Cube n) : hammingDist (x+y) c=hammingDist x (c+y) := by
  unfold hammingDist
  apply congrArg Finset.card
  apply filter_congr
  intro j _
  exact (show ∀ a b d : F, a+b≠d ↔ a≠d+b from by decide) _ _ _

theorem row_agreements {K n : ℕ} (bases : Fin K → Frame n) (P : Finset (Fin K × Fin n))
    (u c : Fin K × Fin n → F) (i : Fin K)
    (opp : ∀ j, (i,j)∈P → u (i,j) ≠ c (i,j)) (x : Cube n) (hx : x∈cylinder (readings bases) P u) :
    (agreeing_bits (readings bases) (free_row P i) c x).card +
      hammingDist (bases i x) (fun j => c (i,j)) = n := by
  classical
  let A := univ.filter fun j => bases i x j = c (i,j)
  have fixed : ∀ z ∈ P, readings bases z x=u z := by simpa only [cylinder,mem_filter,mem_univ,true_and] using hx
  have eqn : agreeing_bits (readings bases) (free_row P i) c x = A.image (Prod.mk i) := by
    ext ⟨l,j⟩
    simp only [agreeing_bits,free_row,mem_filter,mem_sdiff,mem_product,mem_singleton,
      mem_univ,and_true,mem_image,A,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,_⟩,h⟩
      exact ⟨j,h,rfl,rfl⟩
    · rintro ⟨v,h,rfl,rfl⟩
      refine ⟨⟨rfl,?_⟩,h⟩
      intro overlap
      exact opp v overlap ((fixed (i,v) overlap).symm.trans h)
  rw [eqn,card_image_of_injective _ (fun j k h => congrArg Prod.snd h)]
  simpa [A,hammingDist] using
    card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (p:=fun j => bases i x j=c (i,j))

end Green53PairedComplements

#print axioms Green53PairedComplements.free_row
#print axioms Green53PairedComplements.shift_distance
#print axioms Green53PairedComplements.row_agreements
