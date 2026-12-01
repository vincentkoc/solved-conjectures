import Green51ShearErasureMatrixLaw

/-! # Uniform laws for surjective linear images of rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledCoverPaths Green51BalancedOmissions
open scoped Classical

namespace Green51ShearErasureCodes

variable {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup W] [Module F W] [Fintype W]

theorem uniform_linear_image (L : V →ₗ[F] W) (onto : Function.Surjective L) (P : W → Prop) :
    event_mean (fun v => P (L v))=event_mean P := by
  apply law_of_constant_fibres L _ P
  intro w
  obtain ⟨v,rfl⟩ := onto w
  have count := attained_fibre L v
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at count
  have cardW := Module.card_eq_pow_finrank (K:=F) (V:=W)
  rw [ZMod.card] at cardW
  rw [←cardW] at count
  rw [event_card,count_filter]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [one_mul]
  exact_mod_cast count

theorem uniform_rows (L : V →ₗ[F] W) (onto : Function.Surjective L) (t : ℕ) (P : (Fin t → W) → Prop) :
    event_mean (fun B : Fin t → V => P (fun j => L (B j)))=event_mean P := by
  apply uniform_linear_image (L.compLeft (Fin t))
  intro w
  choose a ha using fun j => onto (w j)
  exact ⟨a,funext ha⟩

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.uniform_linear_image
#print axioms Green51ShearErasureCodes.uniform_rows
