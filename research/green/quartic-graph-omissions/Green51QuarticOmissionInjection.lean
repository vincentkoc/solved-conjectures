import Green51QuarticTraceObservations
import Green51SimultaneousReciprocalKernels

/-! # Reconstructing the omitted points of quartic graphs -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def reconstruct (p : Kˣ×K) : K×K := ((p.1:K)⁻¹,p.2*((p.1:K)⁻¹)^3)

theorem reconstruct_injective : Function.Injective (reconstruct (K := K)) := by
  rintro ⟨s,t⟩ ⟨v,w⟩ eq
  have left : (s:K)⁻¹=(v:K)⁻¹ := congrArg Prod.fst eq
  obtain rfl := Units.ext (inv_injective left)
  have right : t*((s:K)⁻¹)^3=w*((s:K)⁻¹)^3 := congrArg Prod.snd eq
  exact Prod.ext rfl (mul_right_cancel₀ (pow_ne_zero 3 (inv_ne_zero s.ne_zero)) right)

variable {I : Type*} [Fintype I]

theorem zeros_missed (d u b a z : I → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) :
    zeros (leftMap u b a) (rightMap u b a) (reciprocalMap u d) ≤
      (missed (fun i => quartic (d i) (u i) (b i) (a i) (z i))).card := by
  classical
  apply card_le_card_of_injOn reconstruct
  · rintro ⟨s,t⟩ mem
    have eq : equation (leftMap u b a) (rightMap u b a) (reciprocalMap u d) (s,t)=0 := by
      simpa only [Set.mem_setOf_eq,Finset.mem_coe,mem_filter,mem_univ,true_and] using mem
    apply (mem_missed _ _ _).mpr
    refine ⟨inv_ne_zero s.ne_zero,?_⟩
    intro i hit
    have yes := (quartic_hit (d i) (u i) (b i) (a i) (z i) (s:K)⁻¹ (t*((s:K)⁻¹)^3)
      (non i) (inv_ne_zero s.ne_zero) odd).mp hit
    have no := congrFun eq i
    rw [row_equation] at no
    simp only [inv_inv,mul_div_cancel_right₀ _ (pow_ne_zero 3 (inv_ne_zero s.ne_zero))] at yes
    exact zero_ne_one (no.symm.trans yes)
  · exact reconstruct_injective.injOn

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.reconstruct_injective
#print axioms Green51QuarticGraphs.zeros_missed
