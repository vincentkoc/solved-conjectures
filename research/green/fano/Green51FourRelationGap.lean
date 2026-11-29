import Green51FanoPacking
import Green51DirectionDensity

/-! # A gap between one eighth and one quarter -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Module F H] [Fintype H] [DecidableEq H]
theorem kernel_density (D : Finset G) (L : G →ₗ[F] H) (hit : ∀ d ∈ D,L d ≠ 0) :
    ∃ A : Finset G, (∀ d ∈ D, d ∉ A+A) ∧ Fintype.card G ≤ Fintype.card H*A.card := by
  obtain ⟨A,avoids,large⟩ := Green51DirectionDensity.pullback D {0} L (by simpa using hit)
  exact ⟨A,avoids,by simpa [mul_comm] using large⟩

theorem fano_not_colourable {D : Finset G} (fano : HasFano D) : ¬ Colourable D := by
  rintro ⟨L,h⟩
  obtain ⟨A,avoid,lo⟩ := kernel_density D L h
  have hi := fano_density fano avoid
  rw [show Fintype.card Pair = 4 by decide] at lo
  have pos := Fintype.card_pos (α:=G)
  omega

theorem three_coordinates (D : Finset G) (zero : 0 ∉ D) (size : D.card ≤ rank D+4) :
    ∃ L : G →ₗ[F] F × Pair, ∀ d ∈ D,L d ≠ 0 := by
  classical
  obtain ⟨B,bd,card,_,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn F (D:Set G)
  obtain ⟨f,ones⟩ := Module.exists_dual_forall_apply_eq_one ind
  change ∀ x ∈ B, f x=1 at ones
  let R := D \ B
  have small : R.card ≤ 4 := by
    rw [show R=D\B from rfl,card_sdiff_of_subset (show B ⊆ D from bd),card]
    change D.card - rank D ≤ 4
    omega
  have zeroR : 0 ∉ R := fun h => zero (mem_sdiff.mp h).1
  have budget : R.card ≤ rank R+3 := by
    by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      let U := Submodule.span F (R:Set G)
      have xx : x ∈ U := Submodule.subset_span hx
      let : Nontrivial U := ⟨⟨⟨x,xx⟩,0,fun h => zeroR ((show x=0 from congrArg (fun a:U => (a:G)) h) ▸ hx)⟩⟩
      have pos : 0<rank R := Module.finrank_pos (R:=F) (M:=U)
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨g,hg⟩ := Green51DirectionRetraction.two_coordinates R zeroR budget
  refine ⟨f.prod g,?_⟩
  intro d hd hz
  by_cases hb : d∈B
  · exact one_ne_zero ((ones _ hb).symm.trans (congrArg Prod.fst hz))
  · exact hg _ (mem_sdiff.mpr ⟨hd,hb⟩) (congrArg Prod.snd hz)

theorem fano_dichotomy (D : Finset G) (zero : 0 ∉ D) (size : D.card ≤ rank D+4) :
    (Colourable D ∧ ∃ A : Finset G, (∀ d∈D,d∉A+A) ∧ Fintype.card G ≤ 4*A.card) ∨
    (HasFano D ∧ ∃ A : Finset G, (∀ d∈D,d∉A+A) ∧ 8*A.card=Fintype.card G ∧
      ∀ B : Finset G,(∀ d∈D,d∉B+B) → B.card≤A.card) := by
  by_cases colour : Colourable D
  · left
    obtain ⟨L,h⟩ := colour
    obtain ⟨A,avoid,lo⟩ := kernel_density D L h
    exact ⟨⟨L,h⟩,A,avoid,by simpa only [show Fintype.card Pair=4 by decide] using lo⟩
  · right
    have fano := fano_of_bad zero size colour
    obtain ⟨L,h⟩ := three_coordinates D zero size
    obtain ⟨A,avoid,lo⟩ := kernel_density D L h
    rw [show Fintype.card (F×Pair)=8 by decide] at lo
    have eq := le_antisymm (fano_density fano avoid) lo
    exact ⟨fano,A,avoid,eq,fun B hB => by have := fano_density fano hB;omega⟩
end Green51CriticalColours

#print axioms Green51CriticalColours.kernel_density
#print axioms Green51CriticalColours.fano_not_colourable
#print axioms Green51CriticalColours.three_coordinates
#print axioms Green51CriticalColours.fano_dichotomy
