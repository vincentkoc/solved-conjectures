import Green51ConditionedInverseCubicPhase
import Green51FrobeniusTowerCancellation
import Green51PolarBooleanDegrees

/-! # Neutral reciprocal coefficients on the kernel of a linear map -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReducedTrace Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem linear_twist (r : ℕ) (c : ℕ → K) (a x : K) :
    tower (r+1) c x+a*x = tower (r+1) (fun j => if j=0 then c j+a else c j) x := by
  unfold tower
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.succ_ne_zero,ite_false,ite_true,pow_zero,Nat.mul_one,show 4-3=1 by decide,pow_one,add_mul]
  abel

theorem trace_linear_twist (r : ℕ) (c : ℕ → K) (l : Module.Dual F K) :
    ∃ c' : ℕ → K, ∀ x : K, Algebra.trace F K (tower (r+1) c x)+l x =
      Algebra.trace F K (tower (r+1) c' x) := by
  obtain ⟨a,rep⟩ := Green51GoldForms.represent (Algebra.trace F K) (Algebra.trace_ne_zero F K) l
  refine ⟨fun j => if j=0 then c j+a else c j,fun x => ?_⟩
  rw [rep x,←map_add,linear_twist]

theorem tower_twist_degree (r : ℕ) (c : ℕ → K) (l : Module.Dual F K) :
    Degree (r+1) (fun x : K => Algebra.trace F K (tower (r+1) c x)+l x) := by
  obtain ⟨c',eq⟩ := trace_linear_twist r c l
  simp_rw [eq]
  exact tower_degree (r+1) (Algebra.trace F K).toAddMonoidHom c'

theorem neutral_fibre (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) {ε : ℝ}
    (near : ∀ c' : ℕ → K,-ε ≤ shearMean (r+1) c') :
    -ε ≤ (cellSum L (fun x : K => additive (tower (r+1) c x)) 0:ℝ)/(Fintype.card K:ℝ) := by
  classical
  let _ : Finite (Module.Dual F K) := Finite.of_injective (fun l : Module.Dual F K => (l : K → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F K) := Fintype.ofFinite _
  rw [scaled_projection,le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  simp only [map_zero,sign_zero,Int.cast_one,one_mul]
  have each (l : Module.Dual F K) : -ε ≤
      ((∑ x : K,additive (tower (r+1) c x)*sign (l (L x)):ℤ):ℝ)/(Fintype.card K:ℝ) := by
    obtain ⟨c',h⟩ := trace_linear_twist r c (l.comp L)
    have eq (x : K) : additive (tower (r+1) c x)*sign (l (L x))=additive (tower (r+1) c' x) := by
      change sign (Algebra.trace F K _)*sign ((l.comp L) x)=_
      rw [←sign_sum,h]
      rfl
    simpa only [eq] using (show -ε ≤ ((∑ x : K,additive (tower (r+1) c' x):ℤ):ℝ)/(Fintype.card K:ℝ) from near c')
  have total := sum_le_sum (s := (univ : Finset (Module.Dual F K))) (fun l _ => each l)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (-ε)] using total

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.linear_twist
#print axioms Green51CompressedCubicRows.trace_linear_twist
#print axioms Green51CompressedCubicRows.tower_twist_degree
#print axioms Green51CompressedCubicRows.neutral_fibre
