import Green51BilinearGraph
import Green51FourRelationSumsets
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Sharpness in unbounded binary dimensions -/

namespace Green51FanoGraphs
open Finset Green53ParityThreshold Green51CriticalColours Green51Nullity
open scoped Classical Pointwise
variable {K : Type*} [Field K] [Module F K] [Fintype K] [DecidableEq K]

def vertical (t : ℕ) : K →ₗ[F] Ambient K t :=
  (0 : K →ₗ[F] V K t).prod ((0 : K →ₗ[F] V K t).prod LinearMap.id)

set_option maxHeartbeats 500000 in
theorem graph_sharp (t : ℕ) (dim : Module.finrank F K=3) :
    let G := Ambient K t
    let A := graph (K:=K) t
    Module.finrank F G = 6*t+3 ∧ Fintype.card G = 8*A.card ∧
      (A+A)ᶜ.card=7 ∧ rank (A+A)ᶜ=3 ∧ ¬Colourable (A+A)ᶜ := by
  classical
  let A := graph (K:=K) t
  let L := vertical (K:=K) t
  let D := (A+A)ᶜ
  have inj : Function.Injective L := fun _ _ h => congrArg (fun z : Ambient K t => z.2.2) h
  have missing (x : Ambient K t) : x ∈ D ↔ ∃ c : K,c ≠ 0 ∧ L c=x := by
    obtain ⟨a,b,c⟩ := x
    change (a,b,c) ∈ (graph (K:=K) t+graph t)ᶜ ↔ _
    rw [mem_compl,sum_iff]
    constructor
    · intro h
      push Not at h
      exact ⟨c,h.2.2,by rcases h with ⟨rfl,rfl,_⟩;rfl⟩
    · rintro ⟨z,hz,eq⟩
      cases eq
      simpa [L,vertical] using hz
  have deq : D = (univ.erase (0:K)).map ⟨L,inj⟩ := by
    ext x
    simp only [missing,mem_map,mem_erase,mem_univ,and_true,Function.Embedding.coeFn_mk]
  have sp : Submodule.span F (D:Set (Ambient K t)) = L.range := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro x hx
      obtain ⟨z,_,rfl⟩ := (missing x).mp hx
      exact ⟨z,rfl⟩
    · rintro x ⟨z,rfl⟩
      by_cases nz : z=0
      · simp [nz]
      · exact Submodule.subset_span ((missing _).mpr ⟨z,nz,rfl⟩)
  have vsize : Fintype.card K=8 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
    decide
  have ld : Module.finrank F L.range = 3 := (LinearMap.finrank_range_of_inj inj).trans dim
  have fano : HasFano D := by
    refine ⟨L.range,ld,?_⟩
    rintro x ⟨z,rfl⟩ nz
    exact (missing _).mpr ⟨z,fun h => nz (by simp [h]),rfl⟩
  change Module.finrank F (Ambient K t)=_ ∧ Fintype.card (Ambient K t)=8*A.card ∧ D.card=7 ∧ rank D=3 ∧ _
  refine ⟨?_,?_,?_,?_,fano_not_colourable fano⟩
  · simp [Ambient,V,Module.finrank_prod,Module.finrank_pi_fintype,dim];omega
  · simp only [Ambient,Fintype.card_prod,A,graph_card,vsize];ring
  · rw [deq,card_map,card_erase_of_mem (mem_univ _),card_univ,vsize]
  · exact (congrArg (fun U : Submodule F (Ambient K t) => Module.finrank F U) sp).trans ld

theorem threshold_examples (t : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Module F G) (_ : Fintype G)
      (_ : DecidableEq G) (A : Finset G),
      Module.finrank F G=6*t+3 ∧ 8*A.card=Fintype.card G ∧ (A+A)ᶜ.card=7 ∧
      rank (A+A)ᶜ=3 ∧ ¬Colourable (A+A)ᶜ := by
  classical
  let K := GaloisField 2 3
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨d,s,c,r,h⟩ := graph_sharp (K:=K) t (GaloisField.finrank 2 (by decide : 3≠0))
  exact ⟨Ambient K t,inferInstance,inferInstance,inferInstance,inferInstance,graph t,d,s.symm,c,r,h⟩
end Green51FanoGraphs

#print axioms Green51FanoGraphs.vertical
#print axioms Green51FanoGraphs.graph_sharp
#print axioms Green51FanoGraphs.threshold_examples
