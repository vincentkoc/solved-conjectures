import Green53MaskTowerTransport
import Green53BaseTypeSpectrum

/-! # A single quadratic partition realizes all ordered mask laws at each dimension -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53ColourProducts Green53CommonShiftSpace Green53ErasedGeometry
open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2

theorem mask_models (d : ℕ) : ∃ n,2*n=(d+1)*(d+2) ∧
    Nonempty (MaskModel d (Binary n) (Binary (d+1))) := by
  induction d with
  | zero => exact ⟨1,rfl,⟨initial_mask⟩⟩
  | succ d ih =>
    obtain ⟨n,dim,⟨E⟩⟩ := ih
    let V := Binary (d+1)
    let U := F × (V × Binary n)
    let m := 1+(d+1)+n
    let e : U ≃ₗ[F] Binary m := (Module.finBasisOfFinrankEq F U (n:=m) (by
      simp [U,V,Binary,m,Module.finrank_prod,Nat.add_assoc])).equivFun
    let j : (F × V) ≃ₗ[F] Binary (d+2) := (Module.finBasisOfFinrankEq F _ (n:=d+2) (by
      simp [V,Binary,Module.finrank_prod];omega)).equivFun
    refine ⟨m,?_,⟨reindex_mask (extend_mask E) e j⟩⟩
    dsimp only [m];nlinarith

theorem weight_one {U V : Type*} [Fintype U] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (f : U→V) (Y : Set V) :
    spectrum_weight f Y (fun _ => 1)=Nat.card (selected_doubles f Y) := by
  simp [spectrum_weight,Nat.card_eq_fintype_card]

theorem exact_mask_law (d : ℕ) : ∃ n,2*n=(d+1)*(d+2) ∧
    ∃ (q : Binary n → Binary (d+1)) (tag : Binary (d+1)→ℕ),
      (∀ i,Degree 2 (fun x => q x i)) ∧ uniform_fibres q ∧
      (∀ v,tag v≤d) ∧ (∀ i,i≤d → Nat.card {v // tag v=i}=if i=0 then 2 else 2^i) ∧
      ∀ Y, (∃ y∈Y,tag y=0) →
        (∀ g,spectrum_weight q Y g=rank_schedule 2 (type_flags d tag Y) g 1) ∧
        Nat.card (selected_doubles q Y)=rank_schedule 2 (type_flags d tag Y) (fun _ => 1) 1 := by
  obtain ⟨n,dim,⟨E⟩⟩ := mask_models d
  refine ⟨n,dim,E.value,E.tag,quadratic_coordinates _ _ E.quadratic,E.balanced,E.bounded,E.fibres,?_⟩
  intro Y basal
  have h : seen E.tag Y 0=true := by simpa [seen] using basal
  exact ⟨E.law Y h,(weight_one E.value Y).symm.trans (E.law Y h _)⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.mask_models
#print axioms Green53MaskSpectrum.weight_one
#print axioms Green53MaskSpectrum.exact_mask_law
