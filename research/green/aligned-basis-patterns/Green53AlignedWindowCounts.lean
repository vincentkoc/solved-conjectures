import Green53AlignedScaleWindows
import Green53AlignedBasisCharts

/-! # Uniform positive density and central counts after erasures -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset
open Green53AlignedBallPatterns (outside pattern_slab damaged_starts)
open scoped Classical Pointwise
variable {J I P : Type*} [Fintype J] [Fintype I] [Fintype P]

theorem robust_box (W : Submodule F (J → F)) (b : I → (J → F) ≃ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) (E : Finset (J → F)) (R T w : ℕ) (tp : 0<T) (wp : 0<w)
    (large : 2*(Fintype.card I*Fintype.card P)*Fintype.card J ≤ T^2)
    (room : 2*R+(Fintype.card I*Fintype.card P+(w-1)+Module.finrank F ((J → F) ⧸ W)) < Fintype.card J) :
    2^Fintype.card J ≤ small_box_cost (Fintype.card I*Fintype.card P) T w*
      ((univ.filter fun x : J → F => ∀ v, x+p v∈outside b c R \ E).card+Fintype.card P*E.card) := by
  classical
  let r := Fintype.card I*Fintype.card P+(w-1)+Module.finrank F ((J → F) ⧸ W)
  let G := pattern_slab (fun i => (b i).toLinearMap) c p r
  have bound := box_pattern W (fun i => (b i).toLinearMap) π agree c p T w tp wp large
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply (damaged_starts G p E).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨good,avoid⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _,fun v => mem_sdiff.mpr ⟨?_,avoid v⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have near := ((mem_filter.mp good).2 i v).1
  change Fintype.card J ≤ 2*hammingDist (b i (x+p v)) (c i)+r at near
  change 2*R+r<Fintype.card J at room
  omega

theorem finite_central (W : Submodule F (J → F)) (b : I → (J → F) ≃ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) (E : Finset (J → F)) (R : ℕ)
    (room : 2*R+(Fintype.card I*Fintype.card P+Module.finrank F ((J → F) ⧸ W)) < Fintype.card J) :
    let m := Fintype.card I*Fintype.card P
    2^Fintype.card J ≤ (4*2^(2^m)*(4*(m+1)+1)^m)*(Nat.sqrt (Fintype.card J)+1)^m*
      ((univ.filter fun x : J → F => ∀ v, x+p v∈outside b c R \ E).card+Fintype.card P*E.card) := by
  have bound := cutoff_large (Fintype.card I*Fintype.card P) (Fintype.card J)
  exact (robust_box W b π agree c p E R _ 1 bound.1 Nat.zero_lt_one bound.2 (by simpa using room)).trans
    (Nat.mul_le_mul_right _ (central_cost_bound _ _))

theorem finite_root_window (W : Submodule F (J → F)) (b : I → (J → F) ≃ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) (E : Finset (J → F)) (R L : ℕ) (lp : 0<L)
    (room : 2*R+(Fintype.card I*Fintype.card P+(Nat.sqrt (Fintype.card J)+1)/L+
      Module.finrank F ((J → F) ⧸ W)) < Fintype.card J) :
    let m := Fintype.card I*Fintype.card P
    2^Fintype.card J ≤ (4*2^(2^m)*(4*(m+1)*L+1)^m)*
      ((univ.filter fun x : J → F => ∀ v, x+p v∈outside b c R \ E).card+Fintype.card P*E.card) := by
  have bound := cutoff_large (Fintype.card I*Fintype.card P) (Fintype.card J)
  exact (robust_box W b π agree c p E R _ ((Nat.sqrt (Fintype.card J)+1)/L+1) bound.1
    (Nat.zero_lt_succ _) bound.2 (by simpa using room)).trans
    (Nat.mul_le_mul_right _ (scaled_cost_bound _ _ _ lp))
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.robust_box
#print axioms Green53AlignedGaussianWindows.finite_central
#print axioms Green53AlignedGaussianWindows.finite_root_window
