import Green53HalfPairCoordinates

/-! # A binary shear recording the parity in every coordinate pair -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

private def previous {n : ℕ} (j : Fin n) : Fin n := ⟨j.val-1,by omega⟩

private def shear_map (n : ℕ) : Cube n →ₗ[F] Cube n := LinearMap.pi fun j =>
  if j.val%2=1 then (LinearMap.proj (R:=F) (φ:=fun _ : Fin n => F) j)+(LinearMap.proj (R:=F) (φ:=fun _ : Fin n => F) (previous j)) else LinearMap.proj (R:=F) (φ:=fun _ : Fin n => F) j

private theorem shear_apply {n : ℕ} (x : Cube n) (j : Fin n) :
    shear_map n x j = if j.val%2=1 then x j + x (previous j) else x j := by
  by_cases odd : j.val%2=1 <;> simp [shear_map,odd]

def pair_shear (n : ℕ) : Cube n ≃ₗ[F] Cube n :=
  LinearEquiv.ofInvolutive (shear_map n) (by
    intro x
    funext j
    by_cases odd : j.val%2=1
    · have even : (previous j).val%2 ≠ 1 := by dsimp [previous]; omega
      simp [shear_apply,odd,even,add_assoc,ZModModule.add_self]
    · simp [shear_apply,odd])

theorem shear_first {n : ℕ} (x : Cube n) (k : Fin (n/2)) : pair_shear n x (first_slot k)=x (first_slot k) := by
  change shear_map n x (first_slot k)=_
  simp [shear_apply,first_slot]

theorem shear_second {n : ℕ} (x : Cube n) (k : Fin (n/2)) :
    pair_shear n x (second_slot k)=x (second_slot k)+x (first_slot k) := by
  change shear_map n x (second_slot k)=_
  have back : previous (second_slot k)=first_slot k := by apply Fin.ext; simp [previous,second_slot,first_slot]
  have odd : (second_slot k).val%2=1 := by dsimp [second_slot]; omega
  simp [shear_apply,odd,back]

end Green53PairedComplements

#print axioms Green53PairedComplements.pair_shear
#print axioms Green53PairedComplements.shear_first
#print axioms Green53PairedComplements.shear_second
