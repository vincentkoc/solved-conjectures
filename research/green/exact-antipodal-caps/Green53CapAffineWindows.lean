import Green53AntipodalCapSumset
import Green53AntipodalCosetDistance

/-! # Codimension bounds for subspaces in the surviving sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem common_zero_subspace {K n h : ℕ} (b : Fin K → Frame n) (size : h≤n) :
    ∃ W : Submodule (ZMod 2) (Cube n), n≤Module.finrank (ZMod 2) W+K*h ∧
      ∀ x∈W,∀ i,h≤(zeros (b i x)).card := by
  classical
  let L : Cube n →ₗ[ZMod 2] (Fin K × Fin h → ZMod 2) := LinearMap.pi fun z =>
    (LinearMap.proj (R:=ZMod 2) (φ:=fun _ : Fin n => ZMod 2) (Fin.castLE size z.2)).comp (b z.1).toLinearMap
  refine ⟨L.ker,?_,?_⟩
  · have dim := L.finrank_range_add_finrank_ker
    have cap := Submodule.finrank_le L.range
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_prod] at dim cap
    omega
  · intro x hx i
    rw [←Fintype.card_fin h,←card_univ]
    apply card_le_card_of_injOn (Fin.castLE size)
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,congrFun (LinearMap.mem_ker.mp hx) (i,j)⟩
    · exact (Fin.castLE_injective size).injOn

theorem affine_window {K n : ℕ} {b : Fin K → Frame n} (good : exact_caps b)
    (c : Fin K → Cube n) (R : ℕ) (rad : R≤n/2+n/cap_scale K) (proper : R<n)
    (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    (∃ W : Submodule (ZMod 2) (Cube n), n≤Module.finrank (ZMod 2) W+K*(2*(R+1)-n) ∧
      (W:Set (Cube n))⊆erased_uncovered b c R T+erased_uncovered b c R T) ∧
    (∀ (_ : Fin K) (S : AffineSubspace (ZMod 2) (Cube n)),(S:Set (Cube n)).Nonempty →
      (S:Set (Cube n))⊆erased_uncovered b c R T+erased_uncovered b c R T →
      Module.finrank (ZMod 2) S.direction+(2*(R+1)-n)≤n) := by
  obtain ⟨W,size,low⟩ := common_zero_subspace b (show 2*(R+1)-n≤n by omega)
  constructor
  · refine ⟨W,size,fun x hx => (exact_sumset good c R rad T small x).mpr ?_⟩
    intro i
    have cap := low x hx i
    omega
  · intro i S live inside
    obtain ⟨x,hx,cap⟩ := coset_zero_budget (b i) S live
    have y := (exact_sumset good c R rad T small x).mp (inside hx) i
    omega

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.common_zero_subspace
#print axioms Green53ExactMedianCaps.affine_window
