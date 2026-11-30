import Green51PopularFlatUpperTail
import Green51DyadicThresholdParameters
import Green51PopularThresholdLimits

/-! # Per-level upper and lower tails for the popular affine dimension -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

def lower_level (n j : ℕ) := Nat.log 2 n-j-(2*Nat.log 2 (Nat.log 2 n+1)+10)

theorem lower_cost {n j : ℕ} (jl : j≤Nat.log 2 n) :
    lower_level n j≤Nat.log 2 n-multiplicity_cost j := by
  let L := Nat.log 2 n
  let l := Nat.log 2 (L+1)
  have s : L+1≤2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (L+1)).le
  have pow : j+7≤2^(l+4) := by
    rw [show l+4=(l+1)+3 by omega,pow_add]
    change j≤L at jl;omega
  have log := Nat.log_mono_right (b:=2) pow
  rw [Nat.log_pow (by decide)] at log
  have loss := cost_sharp j
  change L-j-(2*l+10)≤L-multiplicity_cost j
  omega

set_option maxHeartbeats 600000 in
theorem dyadic_upper {n x m j : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) (jl : j≤Nat.log 2 n) :
    fraction (above_level E (upper_level n j) (2^j))≤((2:ℝ)^m)⁻¹ := by
  by_cases small : j≤4*Nat.log 2 (Nat.log 2 n+1)+50
  · exact (fraction_mono (above_ordinary E (by positivity) (small_threshold jl small))).trans
      (global_flat_tail E large (by omega) (by omega) left right)
  obtain ⟨thin,power,room⟩ := threshold_parameters large (show n≤2*m+1 by omega) (show m≤n by omega) jl (by omega)
  let k := upper_level n j
  exact weighted_union (k:=k) (h:=2^j) (r:=8*(k+2)) E right thin power (Nat.mul_pos (by decide) (by omega)) (pow_pos (by decide) _) room

noncomputable def dyadic_lower {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (j : ℕ) :
    Finset (Cube x→Cube m) := univ.filter fun f => popular_rank E.toAddEquiv f (2*2^j)<lower_level n j

theorem lower_tail {n x m j : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) (jl : j≤Nat.log 2 n) :
    fraction (dyadic_lower E j)≤9/(2:ℝ)^(m/2) := by
  by_cases fit : j+2*Nat.log 2 (Nat.log 2 n+1)+8≤Nat.log 2 n
  · obtain ⟨budget,jm⟩ := lower_room large (show n≤2*m+1 by omega) fit
    have sub : dyadic_lower E j⊆low_mass E.toAddEquiv j := by
      intro f hf
      by_contra! yes
      simp only [low_mass,mem_filter,mem_univ,true_and,not_lt] at yes
      have size : 2^n≤2^((j+2)*2^j+3)*(popular (sample E.toAddEquiv.toEquiv f) (2*2^j)).card := calc
        2^n=2^x*2^m := by rw [dim,pow_add]
        _≤_ := yes
      have lower := all_dense_lower _ size
      exact (not_lt_of_ge ((lower_cost jl).trans lower)) (mem_filter.mp hf).2
    have raw := (fraction_mono sub).trans (low_mass_fraction _ (jm.trans_le left) left)
    apply raw.trans
    apply le_trans _ (half_decay budget)
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have eq : dyadic_lower E j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h := (mem_filter.mp hf).2
      change popular_rank E.toAddEquiv f (2*2^j)<Nat.log 2 n-j-(2*Nat.log 2 (Nat.log 2 n+1)+10) at h
      omega
    rw [eq];simp [fraction];positivity

noncomputable def level_failure {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (j : ℕ) :=
  above_level E (upper_level n j) (2^j)∪dyadic_lower E j

theorem level_tail {n x m j : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) (jl : j≤Nat.log 2 n) :
    fraction (level_failure E j)≤10/(2:ℝ)^(m/2) := by
  let A := above_level E (upper_level n j) (2^j)
  let B := dyadic_lower E j
  have sum : fraction (A∪B)≤fraction A+fraction B := by
    unfold fraction;rw [←add_div];gcongr;exact_mod_cast card_union_le A B
  have u := dyadic_upper E dim large left right jl
  have d := lower_tail E dim large left right jl
  have inv : ((2:ℝ)^m)⁻¹≤1/(2:ℝ)^(m/2) := by
    rw [←one_div];apply one_div_le_one_div_of_le (by positivity)
    exact exp_le (by omega)
  exact (sum.trans (add_le_add (u.trans inv) d)).trans_eq (by rw [←add_div];norm_num)

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.lower_level
#print axioms Green51PolynomialPopularFlats.lower_cost
#print axioms Green51PolynomialPopularFlats.dyadic_upper
#print axioms Green51PolynomialPopularFlats.dyadic_lower
#print axioms Green51PolynomialPopularFlats.lower_tail
#print axioms Green51PolynomialPopularFlats.level_failure
#print axioms Green51PolynomialPopularFlats.level_tail
