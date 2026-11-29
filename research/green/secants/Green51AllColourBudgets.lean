import Green51SecantSeparation

/-! # Sharp relation budgets for every number of binary coordinates -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
abbrev Coordinates (c:ℕ) := Fin c → F
def Separates {G:Type*} [AddCommGroup G] [Module F G] (D:Finset G) (c:ℕ) : Prop :=
  ∃ L:G →ₗ[F] Coordinates c,∀ d∈D,L d≠0

theorem punctured (n:ℕ) : let D:Finset (Coordinates n):=univ.erase 0
    D.card+1=2^n ∧ rank D=n := by
  classical
  let D:Finset (Coordinates n) := univ.erase 0
  have top : Submodule.span F (D:Set (Coordinates n))=⊤ := by
    apply top_unique
    intro x _
    by_cases e:x=0
    · simp [e]
    · exact Submodule.subset_span (s:=(D:Set (Coordinates n))) (mem_erase.mpr ⟨e,mem_univ _⟩)
  change D.card+1=2^n ∧ Module.finrank F (Submodule.span F (D:Set (Coordinates n)))=n
  refine ⟨?_,?_⟩
  · simpa [Coordinates,D,Fintype.card_fun,ZMod.card] using card_erase_add_one (s:=(univ:Finset (Coordinates n))) (mem_univ (0:Coordinates n))
  · rw [top,finrank_top];simp [Coordinates]

theorem punctured_fails (c:ℕ) : ¬Separates (univ.erase (0:Coordinates (c+1))) c := by
  rintro ⟨L,h⟩
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (by
    intro z hz
    by_contra ne
    exact h _ (mem_erase.mpr ⟨ne,mem_univ _⟩) hz))
  have le := Fintype.card_le_of_injective _ inj
  simp only [Coordinates,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_succ] at le
  have hp : 0<(2:ℕ)^c := by positivity
  omega

theorem all_budgets (b c:ℕ) :
    (∀ n (D:Finset (Coordinates n)),0∉D → D.card ≤ rank D+b → Separates D c)
      ↔ b+c+2<2^(c+1) := by
  constructor
  · intro all
    by_contra! fail
    obtain ⟨size,dim⟩ := punctured (c+1)
    exact punctured_fails c (all (c+1) _ (notMem_erase _ _) (by omega))
  · intro small n D nz budget
    exact separate D nz c (by omega)
end Green51SecantProjection

#print axioms Green51SecantProjection.Coordinates
#print axioms Green51SecantProjection.Separates
#print axioms Green51SecantProjection.punctured
#print axioms Green51SecantProjection.punctured_fails
#print axioms Green51SecantProjection.all_budgets
