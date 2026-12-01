import Green51ShortSyndromeKernel
import Green51ShearErasureMatrixLaw

/-! # Image codes and physical shear generators -/

open scoped Pointwise

open Green51FibreBalance Green51ShearErasureCodes
open scoped Classical

namespace Green51ShortErasureBudgets

abbrev Bits (n : ℕ) := Fin n → F
abbrev Messages (s : ℕ) := Module.Dual F (Bits s)

noncomputable def encoder {n s : ℕ} (B : Fin n → Bits s) : Messages s →ₗ[F] Bits n :=
  LinearMap.pi (fun j => Module.Dual.eval F (Bits s) (B j))

noncomputable def generators {n s : ℕ} (L : Messages s →ₗ[F] Bits n) (j : Fin n) : Bits s :=
  (Module.evalEquiv F (Bits s)).symm ((LinearMap.proj j).comp L)

theorem encoder_generators {n s : ℕ} (L : Messages s →ₗ[F] Bits n) : encoder (generators L)=L := by
  apply LinearMap.ext
  intro φ
  funext j
  change φ ((Module.evalEquiv F (Bits s)).symm ((LinearMap.proj j).comp L))=L φ j
  rw [Module.apply_evalEquiv_symm_apply]
  rfl

theorem image_distance {n s : ℕ} (B : Fin n → Bits s) (d : ℕ) :
    codeDistanceAbove B d ↔ Function.Injective (encoder B) ∧
      ∀ x∈LinearMap.range (encoder B), x≠0 → d<(wordSet n x).card := by
  have supp (φ : Messages s) : wordSet n (encoder B φ)=support B φ := rfl
  constructor
  · intro good
    constructor
    · apply (LinearMap.ker_eq_bot).mp
      rw [eq_bot_iff]
      intro φ zero
      change φ=0
      by_contra hn
      have h := good φ hn
      rw [←supp,show encoder B φ=0 from zero,(word_empty 0).2 rfl,Finset.card_empty] at h
      omega
    · rintro x ⟨φ,rfl⟩ non
      exact good φ (fun h => non (h ▸ (encoder B).map_zero))
  · rintro ⟨inj,dist⟩ φ non
    exact dist (encoder B φ) ⟨φ,rfl⟩ (fun h => non (inj (by simpa using h : encoder B φ=encoder B 0)))

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.Bits
#print axioms Green51ShortErasureBudgets.Messages
#print axioms Green51ShortErasureBudgets.encoder
#print axioms Green51ShortErasureBudgets.generators
#print axioms Green51ShortErasureBudgets.encoder_generators
#print axioms Green51ShortErasureBudgets.image_distance
