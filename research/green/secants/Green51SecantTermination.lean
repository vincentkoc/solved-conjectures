import Green51SecantProjection

/-! # Reduction to a punctured subspace -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem closed_span {D : Finset G}
    (closed : ∀ a∈D,∀ b∈D,a≠b → a+b∈D) :
    ∀ x∈Submodule.span F (D:Set G), x≠0 → x∈D := by
  intro x hx
  have h : x=0 ∨ x∈D := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Or.inr hx
    | zero => exact Or.inl rfl
    | add u v _ _ h k =>
      rcases h with rfl|hu
      · simpa using k
      rcases k with rfl|hv
      · simp [hu]
      by_cases eq:u=v
      · simp [eq,ZModModule.add_self]
      · exact Or.inr (closed _ hu _ hv eq)
    | smul t u _ h =>
      rcases (show ∀ t:F,t=0 ∨ t=1 by decide) t with rfl|rfl <;> simpa
  exact fun nz => h.resolve_left nz

theorem terminal (D : Finset G) (nz : 0∉D) :
    ∃ f : G →ₗ[F] G, let E := D.image f
      0∉E ∧ (∀ v∈Submodule.span F (E:Set G),v≠0 → v∈E) ∧
      E.card + rank D ≤ D.card + rank E := by
  classical
  by_cases all : ∀ a∈D,∀ b∈D,a≠b → a+b∈D
  · refine ⟨LinearMap.id,?_⟩
    simpa using And.intro nz (And.intro (closed_span all) (le_refl (D.card+rank D)))
  · push Not at all
    obtain ⟨a,ha,b,hb,ne,miss⟩ := all
    obtain ⟨l,zero,lt,le⟩ := secant nz ha hb ne miss
    obtain ⟨p,hp⟩ := terminal (D.image l) zero
    refine ⟨p.comp l,?_⟩
    dsimp only at hp ⊢
    rw [image_image] at hp
    change _ ∧ _ ∧ (D.image (fun x => p (l x))).card + _ ≤ _ + _ at hp ⊢
    refine ⟨hp.1,hp.2.1,?_⟩
    let E := D.image (fun x => p (l x))
    change E.card + rank D ≤ D.card + rank E
    have h : E.card + rank (D.image l) ≤ (D.image l).card + rank E := hp.2.2
    omega
termination_by D.card
end Green51SecantProjection

#print axioms Green51SecantProjection.closed_span
#print axioms Green51SecantProjection.terminal
