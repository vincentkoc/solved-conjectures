import Erdos722FiniteCircleDataCounts
import Erdos722FieldDataPeriodWitnesses

/-! A single bounded Frobenius exponent must fit all assigned cross-ratio
coordinates. The finite test detects inconsistent fourth and later images. -/
namespace Erdos722.CircleInterpolation
open Finset Matrix OnePoint
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem common_exponent (g : K →+* L) (S : Finset K) (w : K → L) :
    (∃ f : generated S →+* L,respects S w f) ↔
      ∃! j : Fin (dataDegree p S),∀ x∈S,w x=(g x)^(p^j.val) := by
  classical
  let := ZMod.algebra (generated S) p
  let := charP_of_injective_ringHom g.injective p
  let := ZMod.algebra L p
  let i := g.comp (generated S).subtype
  have bij := bijective_conjugates p i
  have eqv (j : Fin (dataDegree p S)) :
      respects S w (conjugateHom p i j) ↔ ∀ x∈S,w x=(g x)^(p^j.val) := by
    constructor
    · intro ok x hx
      exact (ok x hx).symm.trans (conjugate_apply p i j ⟨x,Subfield.subset_closure hx⟩)
    · intro ok x hx
      exact (conjugate_apply p i j ⟨x,Subfield.subset_closure hx⟩).trans (ok x hx).symm
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨j,eq⟩ := bij.2 f
    refine ⟨j,(eqv j).mp (eq ▸ hf),?_⟩
    intro k hk
    exact bij.1 (unique_assignment ((eqv k).mpr hk) (eq ▸ hf))
  · rintro ⟨j,hj,_⟩
    exact ⟨_,(eqv j).mpr hj⟩

variable [DecidableEq K] [DecidableEq L] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem tested_data_count (g : K →+* L) (ep : E≠⊤) (ec : 2<Fintype.card E)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (S : Finset K) (w : K → L)
    {d n : ℕ} (sk : Nat.card K=p^d) (sl : Nat.card L=p^n) :
    Nat.card {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u}=
      if Nat.card E=Nat.card F ∧ d∣n ∧ ∃! j : Fin (dataDegree p S),∀ x∈S,w x=(g x)^(p^j.val)
      then d/(dataDegree p S) else 0 := by
  classical
  rw [prime_circle_data_count E F p ep ec a b S w sk sl]
  simp only [common_exponent p g S w]

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.common_exponent
#print axioms Erdos722.CircleInterpolation.tested_data_count
