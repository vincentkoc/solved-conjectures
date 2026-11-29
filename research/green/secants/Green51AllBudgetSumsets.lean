import Green51FanoGraphExamples
import Green51AllColourBudgets
import Green51ProjectiveSumsets

/-! # Linear kernels in binary sumsets and the first obstruction -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical Pointwise

theorem original {n c:ℕ} (A:Finset (𝔽₂ n)) (nonempty:A.Nonempty)
    (budget:(A+A)ᶜ.card+c+2<rank (A+A)ᶜ+2^(c+1)) :
    (∃ L:𝔽₂ n →ₗ[F] Coordinates c,(L.ker:Set (𝔽₂ n))⊆↑(A+A:Finset (𝔽₂ n))) ∧
      n ≤ maxCosetDim F (𝔽₂ n) ↑(A+A)+c := by
  classical
  obtain ⟨a,ha⟩ := nonempty
  have zero : 0∈A+A := ZModModule.add_self a ▸ add_mem_add ha ha
  obtain ⟨L,hL⟩ := separate (A+A)ᶜ (by simpa using zero) c budget
  have inside : (L.ker:Set (𝔽₂ n))⊆↑(A+A:Finset (𝔽₂ n)) := by
    intro x hx
    by_contra missing
    exact hL x (mem_compl.mpr missing) hx
  have lo : Module.finrank F L.ker ≤ maxCosetDim F (𝔽₂ n) ↑(A+A) := by
    apply le_csSup
    · refine ⟨n,?_⟩
      rintro _ ⟨P,_,rfl⟩
      simpa [𝔽₂] using Submodule.finrank_le P.direction
    · exact ⟨L.ker.toAffineSubspace,inside,by rw [Submodule.toAffineSubspace_direction]⟩
  have dim := L.finrank_range_add_finrank_ker
  have up := Submodule.finrank_le L.range
  simp only [Coordinates,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim up
  exact ⟨⟨L,inside⟩,by omega⟩

theorem first_obstruction (t c:ℕ) :
    ∃ (G:Type) (_:AddCommGroup G) (_:Module F G) (_:Fintype G) (_:DecidableEq G)
      (A:Finset G),let D:=(A+A)ᶜ
        Module.finrank F G=(2*t+1)*(c+1) ∧ Fintype.card G=2^(c+1)*A.card ∧
        D.card+1=2^(c+1) ∧ rank D=c+1 ∧ ¬Separates D c := by
  classical
  let K:=GaloisField 2 (c+1)
  letI : Fintype K := Fintype.ofFinite _
  have dim : Module.finrank F K=c+1 := GaloisField.finrank 2 (by omega)
  obtain ⟨card,rank,den,bad⟩ := Green51SecantExamples.graph_obstruction (K:=K) t c dim
  refine ⟨Green51FanoGraphs.Ambient K t,inferInstance,inferInstance,inferInstance,inferInstance,
    Green51FanoGraphs.graph t,?_,den,card,rank,bad⟩
  simp [Green51FanoGraphs.Ambient,Green51FanoGraphs.V,Module.finrank_prod,Module.finrank_pi_fintype,dim]
  ring
end Green51SecantProjection

#print axioms Green51SecantProjection.original
#print axioms Green51SecantProjection.first_obstruction
