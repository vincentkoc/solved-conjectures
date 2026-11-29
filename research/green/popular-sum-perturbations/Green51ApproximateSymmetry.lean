import Green51CentralShellCutoff
import Green51ShellEditReserve

/-! # Coordinate-symmetric approximation and the density of its retained central layers -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Real Green50Downsets Green50Sharp Green51SymmetricLayers
open scoped Classical Pointwise

def NearlyInvariant {n : ℕ} (A : Finset (Cube n)) : Prop :=
  ∃ D : Finset (Cube n), PermutationInvariant D ∧
    (D\A).card ≤ reserve n (width n) ∧ (A\D).card ≤ reserve n (width n)

theorem radial_near {n : ℕ} {A : Finset (Cube n)} (h : PermutationInvariant A) : NearlyInvariant A :=
  ⟨A,h,by simp,by simp⟩

theorem edit_density {n w : ℕ} (A D : Finset (Cube n)) (h : (A\D).card ≤ reserve n w) :
    (A.dens:ℝ) ≤ (D.dens:ℝ) + 1/((n:ℝ)+1)^2 := by
  have cmp := card_sdiff_add_card_inter A D
  have sub : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have bound : A.card ≤ D.card + reserve n w := by omega
  have f := Nat.div_mul_le_self (2^(n-w)) (4*(n+1)^2)
  change reserve n w * (4*(n+1)^2) ≤ _ at f
  have p : 2^(n-w) ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have small : reserve n w * (n+1)^2 ≤ 2^n := by nlinarith
  have ir := (Nat.cast_le (α:=ℝ)).mpr small
  have mass := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast at ir mass
  rw [cube_density,cube_density]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right mass (sq_nonneg ((n:ℝ)+1))]

theorem near_core {n : ℕ} (pos : 0 < n) (A : Finset (Cube n)) (near : NearlyInvariant A) :
    ∃ R : Finset (Cube n), PermutationInvariant R ∧
    (A.dens:ℝ) ≤ (R.dens:ℝ) + 3/((n:ℝ)+1)^2 ∧
    R+R ⊆ frequent A (reserve n (width n)) := by
  obtain ⟨D,inv,delete,insert⟩ := near
  refine ⟨trim (width n) D,trim_invariant _ inv,?_,finite_transfer D A inv delete⟩
  have first := edit_density A D insert
  have second := gaussian_trim pos D
  simp only [div_eq_mul_inv] at first second ⊢
  linarith

end Green51PopularLayers

#print axioms Green51PopularLayers.NearlyInvariant
#print axioms Green51PopularLayers.radial_near
#print axioms Green51PopularLayers.edit_density
#print axioms Green51PopularLayers.near_core
