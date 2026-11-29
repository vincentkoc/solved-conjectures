import Green51BinaryRelationTests
import Green51DirectionRelations
import Green51DirectionTransport

/-! # Linear retractions onto the shortest odd circuits -/

namespace Green51DirectionRetraction
open Finset Green53ParityThreshold Green51GirthFrame Green51ShortRelationCode
open Green51RelationAssignment Green51DirectionRelations Green51SignaturePacking
open scoped Classical symmDiff
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- With at most three independent binary relations, any chosen shortest odd circuit
receives every connection direction under a linear map fixing the circuit pointwise. -/
theorem fold {D C : Finset G} (hC : ShortestOddCircuit D C) (hD : (relations D).card ≤ 8) :
    ∃ L : G →ₗ[F] G, (∀ c ∈ C, L c = c) ∧ ∀ d ∈ D, L d ∈ C := by
  obtain ⟨sig,rows,complete⟩ := encode hC hD
  obtain ⟨f,fixed,into,balanced⟩ := circuit_map hC sig (fun u =>
    ⟨(mem_even.mp (rows u)).2,(mem_rel.mp (mem_even.mp (rows u)).1).2⟩)
  have even (S : Finset G) (h : S ∈ evens D) : (∑ x ∈ S, f x) = 0 := by
    obtain e | ⟨u,rfl⟩ := complete S h
    · simp [e]
    · exact balanced u
  have circ : (∑ x ∈ C, f x) = 0 := (sum_congr rfl fixed).trans hC.2.2.1
  obtain ⟨L, agrees⟩ := extend_on D f (by
    intro S sub zero
    have s := mem_rel.mpr ⟨sub,zero⟩
    by_cases par : Even S.card
    · exact even S (mem_even.mpr ⟨s,par⟩)
    · have rel := symm_rel s (mem_rel.mpr ⟨hC.1,hC.2.2.1⟩)
      have e : Even (S ∆ C).card := by
        have size := (card_symmDiff_parts S C).2
        have odd := hC.2.1
        rw [Nat.odd_iff] at odd
        rw [Nat.even_iff] at par ⊢
        omega
      have z := even _ (mem_even.mpr ⟨rel,e⟩)
      rwa [Green51FourSpace.subset_sum_add f,circ,add_zero] at z)
  exact ⟨L,fun c hc => (agrees c (hC.1 hc)).trans (fixed c hc),
    fun d hd => agrees d hd ▸ into d hd⟩

/-- This map retracts the whole ambient vector space onto the folded-cube subspace. -/
theorem retract {D C : Finset G} (hC : ShortestOddCircuit D C) (hD : (relations D).card ≤ 8) :
    let U := Submodule.span F (C : Set G)
    ∃ r : G →ₗ[F] U, r.comp U.subtype = LinearMap.id ∧ ∀ d ∈ D, (r d : G) ∈ C := by
  let U := Submodule.span F (C : Set G)
  obtain ⟨L,fixed,lands⟩ := fold hC hD
  obtain ⟨π,hπ⟩ := (LinearMap.id (R:=F) (M:=U)).exists_extend
  have idπ (y : U) : π y = y := LinearMap.congr_fun hπ y
  have onSpan (x : G) (hx : x ∈ U) : L x = x := by
    induction hx using Submodule.span_induction with
    | mem x h => exact fixed x h
    | zero => exact L.map_zero
    | add x y _ _ ih jh => rw [map_add,ih,jh]
    | smul a x _ ih => rw [map_smul,ih]
  refine ⟨π.comp L,?_,?_⟩
  · apply LinearMap.ext
    intro y
    change π (L y) = y
    rw [onSpan y y.property]
    exact idπ y
  · intro d hd
    have inC := lands d hd
    have h := idπ ⟨L d,Submodule.subset_span (s:=(C:Set G)) inC⟩
    change (π (L d) : G) ∈ C
    rw [h]
    exact inC

end Green51DirectionRetraction

#print axioms Green51DirectionRetraction.fold
#print axioms Green51DirectionRetraction.retract
