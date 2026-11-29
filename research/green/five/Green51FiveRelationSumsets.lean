import Green51FiveRelationGap

/-! # Linear subspaces in the canonical sumset -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51Nullity Green51CriticalColours
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem missing_kernel (A:Finset G) (above:Fintype.card G < 8*A.card)
    (bound:(A+A)ᶜ.card≤rank (A+A)ᶜ+5) :
    ∃ L:G →ₗ[F] Pair,(L.ker:Set G) ⊆ ↑(A+A:Finset G) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by have := Fintype.card_pos (α:=G);omega)
  have zero : 0∈A+A := ZModModule.add_self a ▸ add_mem_add ha ha
  have good := (five_iff (A+A)ᶜ (by simpa using zero) bound).mpr (fun hf =>
    (not_lt_of_ge (fano_density hf (fun d h => mem_compl.mp h))) above)
  obtain ⟨L,works⟩ := good
  refine ⟨L,fun x hx => ?_⟩
  change x∈(A+A:Finset G)
  by_contra h
  exact works x (mem_compl.mpr h) hx

theorem original {n:ℕ} (A:Finset (𝔽₂ n)) (above:(1/8:ℝ)<A.dens)
    (bound:(A+A)ᶜ.card≤rank (A+A)ᶜ+5) :
    n ≤ maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A+A)+2 := by
  have cardG : Fintype.card (𝔽₂ n)=2^n := by simp [𝔽₂,𝔽,Fintype.card_fun]
  have den : (A.dens:ℝ)=(A.card:ℝ)/(2:ℝ)^n := by simp [Finset.dens,cardG]
  rw [den,lt_div_iff₀ (by positivity)] at above
  have realBound : (2:ℝ)^n<8*(A.card:ℝ) := by linarith
  have size : Fintype.card (𝔽₂ n)<8*A.card := by rw [cardG];exact_mod_cast realBound
  obtain ⟨L,inside⟩ := missing_kernel A size bound
  have dim := L.finrank_range_add_finrank_ker
  have upper := Submodule.finrank_le L.range
  simp only [Module.finrank_prod,Module.finrank_self] at upper
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  have lower : Module.finrank F L.ker ≤ maxCosetDim F (𝔽₂ n) ↑(A+A) := by
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro _ ⟨B,_,rfl⟩
      simpa [𝔽₂] using Submodule.finrank_le B.direction
    · exact ⟨L.ker.toAffineSubspace,inside,by rw [Submodule.toAffineSubspace_direction]⟩
  change n ≤ maxCosetDim F (𝔽₂ n) ↑(A+A)+2
  omega
end Green51FiveColumns

#print axioms Green51FiveColumns.missing_kernel
#print axioms Green51FiveColumns.original
