import Green51OcticObservationMaps
import Green51CubicOmissionCoordinates

/-! # Omitted octic graph differences away from the degenerate rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicOmissions Green51QuarticGraphs
open scoped Classical

namespace Green51TwistedGraphs

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def family (u a b d e z : I → K) (i : I) := shear (u i) (octicPart (a i) (b i) (d i) (e i)) (z i)

noncomputable def observed (u a b d e : I → K) (p : K×K) : I → F :=
  polynomialPart u d e p.1+leftMap u b a p.1⁻¹+rightMap u b a p.2

theorem genuine_miss (u a b d e z : I → K) (i : I) {h t : K}
    (nu : u i≠0) (nh : h≠0) (odd : Algebra.trace F K 1=1) (zero : observed u a b d e (h,t)=0) :
    ¬∃ x,family u a b d e z i x+family u a b d e z i (x+h)=t*h^3 := by
  intro exists_hit
  have yes := (octic_hit (u i) (a i) (b i) (d i) (e i) (z i) h (t*h^3) nu nh odd).mp exists_hit
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 3 nh)] at yes
  have no := congrFun zero i
  change ((polynomialPart u d e h+leftMap u b a h⁻¹)+rightMap u b a t) i=0 at no
  rw [observation_row] at no
  exact zero_ne_one (no.symm.trans yes)

theorem missed_pair [Fintype I] (u a b d e z : I → K) {h t : K}
    (nh : h≠0) (odd : Algebra.trace F K 1=1) (zero : observed u a b d e (h,t)=0)
    (avoid : ∀ i,u i=0 → t*h^3≠octicPart (a i) (b i) (d i) (e i) h) :
    (h,t*h^3) ∈ missed (family u a b d e z) := by
  apply (mem_missed _ _ _).mpr
  refine ⟨nh,fun i => ?_⟩
  by_cases nu : u i=0
  · rintro ⟨x,hit⟩
    unfold family at hit
    rw [nu,degenerate_row] at hit
    exact avoid i nu hit.symm
  · exact genuine_miss u a b d e z i nu nh odd zero

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.genuine_miss
#print axioms Green51TwistedGraphs.missed_pair
