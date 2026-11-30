import Green51HiddenCarrierDecision
import Green51QueryLikelihoodSupport

/-! # Optimal success and the unsupported fraction of ambient queries -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green51HiddenFlatSampling
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty V]

noncomputable def success (h m : ℕ) (s : I → Finset V) (rule : (Fin h → V) → I) : ℝ :=
  (correct (votes s) rule:ℝ)/((Fintype.card I:ℝ)*(m:ℝ)^h)
noncomputable def optimum (h m : ℕ) (s : I → Finset V) : ℝ :=
  (occupied (fun a : Fin h → V => votes s a):ℝ)/((Fintype.card I:ℝ)*(m:ℝ)^h)

theorem score_bound (h m : ℕ) (s : I → Finset V) (rule : (Fin h → V) → I) :
    success h m s rule≤ optimum h m s :=
  div_le_div_of_nonneg_right (by exact_mod_cast hits_le_support (votes s) rule) (by positivity)

theorem optimum_attained (h m : ℕ) (s : I → Finset V) : ∃ rule : (Fin h → V) → I,success h m s rule=optimum h m s := by
  obtain ⟨g,e⟩ := decoder_attains (fun a : Fin h → V => votes s a)
  exact ⟨g,by simp only [success,optimum,e]⟩

theorem exact_gain (h m : ℕ) (s : I → Finset V) (mp : 0< m) (size : Fintype.card V=2*m) :
    optimum h m s=((2:ℝ)^h/(Fintype.card I:ℝ))*(1-unsupported (fun a : Fin h → V => likelihood s a)) := by
  let v := fun a : Fin h → V => votes s a
  have ip : (0:ℝ)< Fintype.card I := by exact_mod_cast Fintype.card_pos (α:=I)
  have z (a : Fin h → V) : likelihood s a=0 ↔ (v a).card=0 := by simp [likelihood,v,Fintype.card_ne_zero]
  have eqs : (univ.filter (fun a : Fin h → V => likelihood s a=0))=univ.filter (fun a => (v a).card=0) := by
    ext a;simp only [mem_filter,mem_univ,true_and,z]
  have counts := congrArg (Nat.cast : ℕ → ℝ) (support_sum v)
  have N : (Fintype.card (Fin h → V):ℝ)=(2:ℝ)^h*(m:ℝ)^h := by simp [Fintype.card_fun,size,mul_pow]
  push_cast only [Nat.cast_add] at counts
  rw [N] at counts
  unfold optimum unsupported
  rw [eqs,N]
  change (occupied v:ℝ)/_=_
  field_simp [ip.ne',(Nat.cast_pos.mpr mp : (0:ℝ)< m).ne']
  nlinarith only [counts]

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.score_bound
#print axioms Green51AdaptiveFlatIdentification.optimum_attained
#print axioms Green51AdaptiveFlatIdentification.exact_gain
