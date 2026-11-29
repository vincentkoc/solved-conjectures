import Green51CircuitEquivalence
import Green51RoundedAddressInputs

/-! # Permuting every direction of a spanning binary circuit by a linear map -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green51MissingMasks Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

noncomputable def full_iso {h : ℕ} {C : Finset (Cube h)} (span : Submodule.span F (C : Set (Cube h))=⊤) :
    Submodule.span F (C : Set (Cube h)) ≃ₗ[F] Cube h :=
  LinearEquiv.ofBijective (Submodule.span F (C : Set (Cube h))).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by rw [span];trivial⟩,rfl⟩⟩

theorem transport {h : ℕ} {C D : Finset (Cube h)} (c : ShortestOddCircuit C C) (d : ShortestOddCircuit D D)
    (span : Submodule.span F (C : Set (Cube h))=⊤) (full : Submodule.span F (D : Set (Cube h))=⊤)
    (π : C ≃ D) : ∃ e : Cube h ≃ₗ[F] Cube h, ∀ i : C,e i.val=(π i).val := by
  obtain ⟨u,hu⟩ := circuit_span_equiv c d π
  refine ⟨((full_iso span).symm.trans u).trans (full_iso full),fun i => ?_⟩
  have eq : (full_iso span).symm i.val = ⟨i.val,Submodule.subset_span i.property⟩ :=
    (full_iso span).injective ((full_iso span).apply_symm_apply _)
  change (u ((full_iso span).symm i.val)).val=(π i).val
  rw [eq];exact hu i

theorem action {h : ℕ} {C : Finset (Cube h)} (c : ShortestOddCircuit C C)
    (span : Submodule.span F (C : Set (Cube h))=⊤) (π : Equiv.Perm C) :
    ∃ e : Cube h ≃ₗ[F] Cube h, ∀ i : C,e i.val=(π i).val := transport c c span span π

theorem map_pairs {h : ℕ} (e : Cube h ≃ₗ[F] Cube h) (A : Finset (Cube h)) (v : Cube h) :
    representatives (A.map e.toEquiv.toEmbedding) (e v) = (representatives A v).map e.toEquiv.toEmbedding := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  simp [representatives,←map_add]

theorem permute {h : ℕ} {C : Finset (Cube h)} (c : ShortestOddCircuit C C)
    (span : Submodule.span F (C : Set (Cube h))=⊤) (A : Finset (Cube h)) (π : Equiv.Perm C) :
    ∃ B : Finset (Cube h), B.card=A.card ∧
      ∀ i : C, (representatives B i.val).card=(representatives A (π i).val).card := by
  obtain ⟨e,law⟩ := action c span π
  refine ⟨A.map e.symm.toEquiv.toEmbedding,card_map _,fun i => ?_⟩
  have eq := map_pairs e.symm A (e i.val)
  rw [e.symm_apply_apply,law] at eq
  rw [eq,card_map]

end Green51FoldedBalance

#print axioms Green51FoldedBalance.full_iso
#print axioms Green51FoldedBalance.transport
#print axioms Green51FoldedBalance.action
#print axioms Green51FoldedBalance.map_pairs
#print axioms Green51FoldedBalance.permute
