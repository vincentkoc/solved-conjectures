import Green51TracePairOrthogonality

/-! # a binary hyperplane cutting a positive weighted orbit below half -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51PowerOrbitOptima

variable {K H : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem negative_character (P : H → K) (S : Finset H) (has : S.Nonempty) (nz : ∀ h∈S,P h≠0) :
    ∃ c : K,(∑ h∈S,additive (P h*c))<0 := by
  classical
  have all : (∑ c : K,∑ h∈S,additive (P h*c))=0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro h ins
    rw [orthogonal,if_neg (nz h ins)]
  by_contra! allpos
  have z : 0 < ∑ h∈S,additive (P h*(0:K)) := by
    simpa [additive,sign_zero] using (show (0:ℤ)<S.card by exact_mod_cast has.card_pos)
  have pos := sum_pos' (fun c (_ : c∈(univ : Finset K)) => allpos c) ⟨0,mem_univ _,z⟩
  linarith

theorem signed_count (P : H → K) (S : Finset H) (c : K) :
    (∑ h∈S,additive (P h*c))=2*((S.filter (fun h => Algebra.trace F K (P h*c)=0)).card:ℤ)-S.card := by
  classical
  have each (h : H) : additive (P h*c)=2*(if Algebra.trace F K (P h*c)=0 then (1:ℤ) else 0)-1 := by
    rcases (show ∀ t : F,t=0 ∨ t=1 from by decide) (Algebra.trace F K (P h*c)) with hz|ho <;>
      simp_all [additive,sign_zero,sign_one]
  rw [sum_congr rfl (fun h _ => each h),sum_sub_distrib,←mul_sum,card_filter]
  push_cast
  simp

theorem strict_half (P : H → K) (S : Finset H) (has : S.Nonempty) (nz : ∀ h∈S,P h≠0) :
    ∃ c : K,2*(S.filter (fun h => Algebra.trace F K (P h*c)=0)).card<S.card := by
  obtain ⟨c,neg⟩ := negative_character P S has nz
  rw [signed_count] at neg
  exact ⟨c,by omega⟩

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.negative_character
#print axioms Green51PowerOrbitOptima.signed_count
#print axioms Green51PowerOrbitOptima.strict_half
