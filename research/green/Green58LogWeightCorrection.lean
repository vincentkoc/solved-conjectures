import Mathlib

/-! A bounded correction from Legendre's factorial weight to the first Mertens weight. -/

namespace Green58LogWeightCorrection
open Finset Real
noncomputable section

theorem step {x : ℝ} (hx : 2 ≤ x) :
    log x/(x*(x-1)) ≤ 4*(1/sqrt (x-1)-1/sqrt x) := by
  let u := sqrt (x-1)
  let v := sqrt x
  have x0 : 0<x := by linarith
  have u0 : 0<u := Real.sqrt_pos.mpr (by linarith)
  have v0 : 0<v := Real.sqrt_pos.mpr x0
  have u2 : u*u=x-1 := Real.mul_self_sqrt (by linarith)
  have v2 : v*v=x := Real.mul_self_sqrt x0.le
  have uv : u≤v := Real.sqrt_le_sqrt (by linarith)
  have h1 : 1≤v := by nlinarith only [v0,v2,hx]
  have hv : v-1≤u := by nlinarith only [u2,v2,h1,u0,sq_nonneg (v-1-u)]
  have l := Real.log_le_sub_one_of_pos v0
  have lv : Real.log v=Real.log x/2 := Real.log_sqrt x0.le
  have hlog : log x ≤ 2*u := by linarith
  have ident : (v-u)*(v+u)=1 := by nlinarith only [u2,v2]
  have delta : 1/u-1/v = 1/(u*v*(v+u)) := by
    field_simp
    nlinarith only [ident]
  change log x/(x*(x-1)) ≤ 4*(1/u-1/v)
  rw [delta, ← u2, ← v2]
  apply (div_le_iff₀ (mul_pos (mul_pos v0 v0) (mul_pos u0 u0))).mpr
  field_simp
  rw [pow_two, v2]
  nlinarith only [mul_le_mul_of_nonneg_right hlog (add_nonneg v0.le u0.le), mul_nonneg u0.le (sub_nonneg.mpr uv)]

theorem primes_correction (Q : ℕ) (hq : 1 ≤ Q) :
    ∑ p ∈ Q.primesLE, log p/((p:ℝ)*(p-1)) ≤ 4*(1-1/sqrt Q) := by
  induction Q, hq using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    have pos : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
    have low : (2:ℝ)≤Q+1 := by exact_mod_cast (by omega : 2≤Q+1)
    have bound := step low
    have del : 0 ≤ log ((Q:ℝ)+1)/(((Q:ℝ)+1)*(((Q:ℝ)+1)-1)) := by
      apply div_nonneg (log_nonneg (by linarith))
      exact mul_nonneg (by linarith) (by linarith)
    rw [Nat.primesLE_succ]
    split_ifs with hp
    · have out : Q+1 ∉ Q.primesLE := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
      rw [sum_insert out]
      push_cast
      ring_nf at bound ih ⊢
      linarith
    · push_cast
      ring_nf at bound del ih ⊢
      linarith

#print axioms Green58LogWeightCorrection.step
#print axioms Green58LogWeightCorrection.primes_correction

end
end Green58LogWeightCorrection
