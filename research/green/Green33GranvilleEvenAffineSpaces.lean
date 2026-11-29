import Green33EvenSpaceDirectionLimit

/-! # Granville's direction question in even-dimensional affine coordinate spaces -/

open Finset Filter Topology Green33EvenSpaceParabola Green33EvenSpaceDirectionLimit
open scoped Classical

namespace Green33GranvilleEvenAffineSpaces

/-- Every line through the origin is parallel to a chord of the point set. -/
def Determines (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Finset V) : Prop :=
  ∀ z : V, z≠0 → ∃ c : F, c≠0 ∧ ∃ x∈P, ∃ y∈P, x-y=c • z

private lemma transport {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (P : Finset V) (h : Determines F P) :
    Determines F (P.map e.toEmbedding) := by
  intro z hz
  obtain ⟨c,hc,x,hx,y,hy,eq⟩ := h (e.symm z) (by simpa using hz)
  refine ⟨c,hc,_,mem_map.mpr ⟨x,hx,rfl⟩,_,mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
  change e x-e y=c • z
  simpa only [map_sub,map_smul,e.apply_symm_apply] using congrArg (fun v => e v) eq

/-- In every even affine dimension over every binary field of sufficiently
large odd degree, the least size of a direction set is asymptotic to
`sqrt (2*q^(dimension-1))`. The choice of degree threshold is uniform in
the affine dimension and in the field of the specified order. -/
theorem all_even_affine_spaces (ε : ℝ) (he : 0<ε) : ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F=2^(2*m+1) →
      (∀ P : Finset (Fin (2*s+2) → F), Determines F P →
        Real.sqrt (2*(Fintype.card F:ℝ)^(2*s+1)) ≤ (P.card:ℝ)) ∧
      ∃ P : Finset (Fin (2*s+2) → F), Determines F P ∧
        (P.card:ℝ) ≤ (1+ε)*Real.sqrt (2*(Fintype.card F:ℝ)^(2*s+1)) := by
  filter_upwards [uniform_optimum ε he] with m hm
  intro s F _ _ _ ord
  obtain ⟨lb,⟨P,hP,sz⟩⟩ := hm s F ord
  have hdim : Module.finrank F (Space F (Fin s → F)) = Module.finrank F (Fin (2*s+2) → F) := by
    simp [Space,Module.finrank_prod]; omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  have hs : Real.sqrt (2*(Fintype.card F:ℝ)^(2*s+1))=2^(index m s+1) := by
    rw [ord,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_succ',
      show (2*m+1)*(2*s+1)+1=(index m s+1)*2 by unfold index; ring,pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [hs]
  constructor
  · intro T hT
    have hv := lb _ (transport e.symm T hT)
    rw [card_map] at hv
    exact_mod_cast hv
  · exact ⟨_,transport e P hP,by simpa using sz⟩

#print axioms all_even_affine_spaces
end Green33GranvilleEvenAffineSpaces
