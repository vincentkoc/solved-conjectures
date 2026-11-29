import Green51FourRelationGap

/-! # The linear kernel in the original sumset -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
theorem four_relations_iff (D : Finset G) (zero : 0∉D) (size : D.card≤rank D+4) :
    Colourable D ↔ ¬HasFano D := ⟨fun col h => fano_not_colourable h col,fun h => by
      by_contra bad
      exact h (fano_of_bad zero size bad)⟩

theorem actual_kernel (A : Finset G) (density : Fintype.card G < 8*A.card)
    (size : (A+A)ᶜ.card ≤ rank (A+A)ᶜ+4) :
    ∃ L : G →ₗ[F] Pair, (L.ker : Set G) ⊆ ↑(A+A) := by
  classical
  have pos : 0<A.card := by have := Fintype.card_pos (α:=G);omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have zero : 0 ∈ A+A := ZModModule.add_self a ▸ add_mem_add ha ha
  have col : Colourable (A+A)ᶜ := (four_relations_iff _ (by simpa using zero) size).2 (fun fano =>
    (not_lt_of_ge (fano_density fano (fun d hd => mem_compl.mp hd))) density)
  obtain ⟨L,h⟩ := col
  refine ⟨L,fun x hx => ?_⟩
  by_contra no
  exact h x (mem_compl.mpr no) hx

theorem original {n : ℕ} (A : Finset (Fin n → F)) (density : 2^n < 8*A.card)
    (size : (A+A)ᶜ.card ≤ rank (A+A)ᶜ+4) :
    n ≤ maxCosetDim F (Fin n → F) ↑(A+A) + 2 := by
  obtain ⟨f,inside⟩ := actual_kernel A (by simpa [Fintype.card_fun,ZMod.card] using density) size
  have dim := f.finrank_range_add_finrank_ker
  have r := Submodule.finrank_le f.range
  simp only [Module.finrank_prod,Module.finrank_self] at r
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  have lower : Module.finrank F f.ker ≤ maxCosetDim F (Fin n → F) ↑(A+A) := by
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro _ ⟨S,_,rfl⟩
      simpa using Submodule.finrank_le S.direction
    · exact ⟨f.ker.toAffineSubspace,inside,by rw [Submodule.toAffineSubspace_direction]⟩
  omega
theorem original_density {n : ℕ} (A : Finset (𝔽₂ n)) (density : (1/8 : ℝ) < A.dens)
    (size : (A+A)ᶜ.card ≤ rank (A+A)ᶜ+4) :
    n ≤ maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A+A) + 2 := by
  apply original A _ size
  have cardG : Fintype.card (𝔽₂ n) = 2^n := by simp [𝔽₂,𝔽,Fintype.card_fun]
  have den : (A.dens : ℝ) = (A.card : ℝ)/(2:ℝ)^n := by
    simp [Finset.dens,cardG]
  rw [den,lt_div_iff₀ (by positivity)] at density
  have bound : (2:ℝ)^n < 8*(A.card:ℝ) := by linarith
  exact_mod_cast bound

end Green51CriticalColours

#print axioms Green51CriticalColours.four_relations_iff
#print axioms Green51CriticalColours.actual_kernel
#print axioms Green51CriticalColours.original
#print axioms Green51CriticalColours.original_density
