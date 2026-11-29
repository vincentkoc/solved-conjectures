import HosoyaShiftedQuotientRelations
import HosoyaPolynomialDominance

/-! Any nonempty reduced denominator prevents even sporadic polynomial
recurrences of fixed order at sufficiently large parameters. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset Filter Polynomial HosoyaAffineAlgebra
open scoped Classical

/-- Earlier coefficients are unrestricted integer functions. Only the
coefficient at the final shift needs a polynomial growth bound. -/
theorem eventual_shift_obstruction (A B : List AffineSite) (nonempty : B≠[])
    (reduced : ∀ u∈B,u∉A) (stepsA : ∀ u∈A,0<u.step) (stepsB : ∀ u∈B,0<u.step)
    (D : ℕ) (P : ℤ[X]) (nz : P≠0) : ∀ᶠ t : ℕ in atTop,∀ c : ℕ → ℤ,
      (∑ j∈range D,(c j:ℚ)*quotient A B (t+j)) + ((P.eval (t:ℤ):ℤ):ℚ)*quotient A B (t+D) ≠ 0 := by
  classical
  have ne : B.toFinset.Nonempty := by
    rcases B with _ | ⟨x,xs⟩
    · contradiction
    · exact ⟨x,by simp⟩
  obtain ⟨u,hu,maximal⟩ := exists_max_image B.toFinset AffineSite.offset ne
  have ub := List.mem_toFinset.mp hu
  let w := shifted u D
  let T := (A.map fun v => shifted v D)++earlier B D
  have wp : 0<w.step := stepsB u ub
  have ok : ∀ v∈T,0<v.step ∧ w≠v := by
    intro v mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨stepsA x hx,fun eq => reduced u ub ((shift_injective D eq).symm ▸ hx)⟩
    · obtain ⟨j,hj,vj⟩ := List.mem_flatMap.mp h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp vj
      exact ⟨stepsB x hx,shift_separates (stepsB u ub) (maximal x (List.mem_toFinset.mpr hx)) (List.mem_range.mp hj)⟩
  let C := clearance w T
  have cp : 0<C := clearance_pos w wp ok
  filter_upwards [dominates_polynomial w wp P C,eventually_eval_nonzero P nz] with t big pn
  intro c rel
  have hit := divides_at_relation A B D t c (P.eval (t:ℤ)) rel
  have sub : w.value t∣values B (t+D) := by simpa [w,shifted_value] using factor_dvd_values ub (t+D)
  have dv : w.value t∣(P.eval (t:ℤ)).natAbs*values T t := by
    have eq : values T t=values A (t+D)*values (earlier B D) t := by
      simp [T,values,List.map_map,Function.comp_def,shifted_value]
    rw [eq,←Nat.mul_assoc]
    exact sub.trans hit
  have bound := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr pn) cp) (clear_values w T t _ dv)
  exact big.not_ge bound

#print axioms eventual_shift_obstruction
end Arxiv.«2211.10788».HosoyaQuotients
