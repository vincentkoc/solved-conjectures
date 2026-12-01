import Green51ReciprocalMomentIdentity
import Green51ReciprocalZeroDirectionSplit
import Green51BinaryIndependenceDensity

/-! # A finite normalized moment with an explicit remainder -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem relative_regular (s : ℕ) (room : 2^s ≤ Fintype.card K) :
    (regularCount K s:ℝ)/(Fintype.card K:ℝ)^s=regularRatio s (Fintype.card K) := by
  have nz : (Fintype.card K:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  induction s with
  | zero => simp [regularCount,numerator,regularRatio]
  | succ s ih =>
    have room' : 2^s ≤ Fintype.card K := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ s)).trans room
    rw [regular_next,Nat.cast_mul,Nat.cast_sub room',Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    rw [show regularRatio (s+1) (Fintype.card K)=regularRatio s (Fintype.card K)*(1-2^s/(Fintype.card K:ℝ)) by
      simp [regularRatio,prod_range_succ],←ih room']
    field_simp [nz] <;> ring

private theorem normalized_algebra {q t r z e v a : ℝ} (hq : q≠0) (ht : t≠0)
    (mom : (q-1)*v=q*z-q*t) (zeros : z+q*r=q*t+a*e) :
    (1-1/q)*(v/t)=q*(1-r/t)-1+a*e/t := by
  have h : (q-1)*v=q*(q*t-q*r-t+a*e) := by linear_combination mom+q*zeros
  calc _ = ((q-1)*v)/(q*t) := by field_simp [ht,hq] <;> ring
       _ = q*(q*t-q*r-t+a*e)/(q*t) := by rw [h]
       _ = _ := by field_simp [ht,hq] <;> ring

theorem normalized_moment [Algebra F K] (s : ℕ) {c : K} (hc : c≠0) (room : 2^s ≤ Fintype.card K) :
    (1-1/(Fintype.card K:ℝ))*((moment s c:ℝ)/(Fintype.card K:ℝ)^s)=
      (Fintype.card K:ℝ)*(1-regularRatio s (Fintype.card K))-1+
      2^s*(exceptionalCount K s:ℝ)/(Fintype.card K:ℝ)^s := by
  rw [←relative_regular s room]
  have hq : (Fintype.card K:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply normalized_algebra (z := (zeroCount K s:ℝ)) hq (pow_ne_zero _ hq)
  · have h := exact_moment s hc
    rw [pow_succ,mul_comm ((Fintype.card K:ℤ)^s)] at h
    exact_mod_cast h
  · have h := zero_components (K := K) s
    rw [pow_succ,mul_comm (Fintype.card K^s)] at h
    exact_mod_cast h

theorem exceptional_density (s : ℕ) :
    (2:ℝ)^(s+1)*(exceptionalCount K (s+1):ℝ)/(Fintype.card K:ℝ)^(s+1) ≤
      2^(2*s+1)/(Fintype.card K:ℝ) := by
  have card : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have count : (exceptionalCount K (s+1):ℝ) ≤ (Fintype.card K:ℝ)^s*2^s := by
    exact_mod_cast exceptional_count_bound (K := K) s
  have w := mul_le_mul_of_nonneg_left count (by positivity : (0:ℝ) ≤ 2^(s+1))
  rw [pow_succ (Fintype.card K:ℝ),div_le_div_iff₀ (mul_pos (pow_pos card _) card) card]
  rw [show (2:ℝ)^(2*s+1)=2^(s+1)*2^s by rw [←pow_add];congr 1;omega]
  nlinarith only [mul_le_mul_of_nonneg_right w card.le]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.relative_regular
#print axioms Green51ReciprocalCubes.normalized_moment
#print axioms Green51ReciprocalCubes.exceptional_density
