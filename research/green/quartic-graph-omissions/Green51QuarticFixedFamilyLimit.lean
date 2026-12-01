import Green51QuarticProportionBounds
import Green51QuarticLogarithmicCover

/-! # The limiting omitted proportion for a fixed number of quartics -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

theorem eventually_small (k : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ N : ℕ,∀ m ≥ N,(k:ℝ)/2^m+4/2^(m/4) < ε := by
  obtain ⟨T,hT⟩ := exists_nat_gt (((k:ℝ)+4)/ε)
  refine ⟨4*T,fun m hm => ?_⟩
  have sr : 0 < (2:ℝ)^(m/4) := by positivity
  have sm : (2:ℝ)^(m/4) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self ..)
  have hn : T ≤ (2:ℕ)^(m/4) := by
    have h : m/4 < 2^(m/4) := Nat.lt_two_pow_self
    omega
  have hr : (T:ℝ) ≤ (2:ℝ)^(m/4) := by exact_mod_cast hn
  have ex := (div_lt_iff₀ positive).mp hT
  calc _ ≤ (k:ℝ)/2^(m/4)+4/2^(m/4) :=
             by linarith only [div_le_div_of_nonneg_left (by positivity : 0 ≤ (k:ℝ)) sr sm]
       _ = ((k:ℝ)+4)/2^(m/4) := (add_div ..).symm
       _ < _ := (div_lt_iff₀ sr).mpr (lt_of_lt_of_le (by linarith only [ex]) (mul_le_mul_of_nonneg_left hr positive.le))

theorem fixed_family_limit (r : ℕ) {ε : ℝ} (positive : 0 < ε) :
    ∃ N : ℕ,∀ m ≥ N,∀ (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K],
      Module.finrank F K=m → Odd m →
      (∀ P : Fin (r+1) → K[X],(∀ i,(P i).natDegree ≤ 4) →
        (1:ℝ)/2^(r+1)-ε < ((missed (fun i x => (P i).eval x)).card : ℝ)/((2^m-1)*2^m)) ∧
      (∃ P : Fin (r+1) → K[X],(∀ i,(P i).natDegree ≤ 4) ∧
        ((missed (fun i x => (P i).eval x)).card : ℝ)/((2^m-1)*2^m) ≤ (1:ℝ)/2^(r+1)) := by
  obtain ⟨N,hn⟩ := eventually_small (r+1) positive
  refine ⟨max N r,?_⟩
  intro m hm K _ _ _ _ dim odd
  obtain ⟨hn',hr⟩ := max_le_iff.mp hm
  constructor
  · intro P deg
    have lo := proportion_lower dim odd P deg
    have err := hn m hn'
    linarith only [lo,err]
  · obtain ⟨P,deg,cap⟩ := attained_upper dim odd hr
    refine ⟨P,deg,?_⟩
    have mpos : 0 < m := by obtain ⟨j,e⟩ := odd;omega
    have qpos : 1 < (2:ℝ)^m := one_lt_pow₀ (by norm_num) (by omega)
    have n : 1 ≤ (2:ℕ)^m := Nat.one_le_two_pow
    apply (div_le_div_iff₀ (mul_pos (by linarith only [qpos]) (by positivity)) (by positivity)).mpr
    have h : ((2:ℝ)^(r+1))*((missed (fun i x => (P i).eval x)).card : ℝ) ≤ ((2:ℝ)^m-1)*2^m := by
      have raw := (Nat.cast_le (α := ℝ)).mpr cap
      push_cast [Nat.cast_sub n] at raw
      exact raw
    linarith only [h]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.eventually_small
#print axioms Green51QuarticGraphs.fixed_family_limit
