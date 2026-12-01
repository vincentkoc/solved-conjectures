import Green91ExposedStarDegrees
import Green91ResidualMarginEvent

/-! # The conditional mean number of possible friendly vertices -/

open Finset Real Green91ExposedStarDegrees Green91ResidualMarginEvent Green91ResidualStarScores
open Green91UniformGraphCube Green91AdaptiveQueryCylinder Green91UniformTranscriptTail
open Green91QueryTranscriptSupport Green91FairTranscriptBudget Green91RevealedMarginBudget

namespace Green91ConditionalFriendlyMean

variable {n : ℕ}

theorem cube_mono {E : Type*} [DecidableEq E] (U p : Finset E) {f g : Finset E → ℝ}
    (h : ∀ A ⊆ U, f (A ∪ p) ≤ g (A ∪ p)) : cube U p f ≤ cube U p g := by
  unfold cube
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ ha =>
    h _ (mem_powerset.1 ha)) (by positivity)

theorem cube_const {E : Type*} [DecidableEq E] (U p : Finset E) (c : ℝ) :
    cube U p (fun _ => c) = c := by
  simp only [cube,Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem flag_le_one {E : Type*} [DecidableEq E] (U p : Finset E) (P : Finset E → Prop) :
    cube U p (fun A => flag (P A)) ≤ 1 := by
  rw [← cube_const U p 1]
  apply cube_mono
  intro A _
  unfold flag
  split <;> norm_num

theorem vertex_mean (hn : 0 < n) (Q p : Finset (Sym2 (Fin n))) (hq : Q ⊆ edges n)
    (s : Finset (Fin n)) (v : Fin n) :
    cube (edges n \ Q) ∅ (fun A => flag (possible Q p (edges n \ Q) s v A)) ≤
      1/2+(2/Real.sqrt n)*((exposed Q p s v).natAbs:ℝ)+((star Q v).card:ℝ)/n := by
  let k := (star (edges n \ Q) v).card
  let d := (star Q v).card
  have hd : k + d + 1 = n := remaining_star Q hq v
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  by_cases light : 2*d≤n
  · have hkn : n ≤ 2*(k+1) := by omega
    have hc : (n:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast hkn
    have hroot : Real.sqrt (2/((k:ℝ)+1)) ≤ 2/Real.sqrt n := by
      rw [show 2/Real.sqrt n = Real.sqrt (4/(n:ℝ)) by rw [Real.sqrt_div (by norm_num)];norm_num]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) npos]
      linarith
    have h := shifted_margin (edges n \ Q) s v (exposed Q p s v).natAbs
    change _ ≤ 1 / 2 + _ * Real.sqrt (2/((k:ℝ)+1)) at h
    apply h.trans
    change _ ≤ 1/2+_+ (d:ℝ)/n
    have hmul := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α:=ℝ) (exposed Q p s v).natAbs)
    linarith only [hmul,div_nonneg (Nat.cast_nonneg (α:=ℝ) d) npos.le]
  · apply (flag_le_one _ _ _).trans
    change _ ≤ 1/2+_+(d:ℝ)/n
    have hdn : (n:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast (show n ≤ 2*d by omega)
    have H : (1/2:ℝ) ≤ (d:ℝ)/n := by rw [le_div_iff₀ npos];linarith
    linarith only [H,mul_nonneg (show (0:ℝ)≤2/Real.sqrt n by positivity)
      (Nat.cast_nonneg (α:=ℝ) (exposed Q p s v).natAbs)]

theorem total (hn : 0 < n) (h : List (Sym2 (Fin n) × Bool)) (hv : valid h)
    (hq : queried h ⊆ edges n) (s : Finset (Fin n)) :
    (∑ v, cube (edges n \ queried h) ∅
      (fun A => flag (possible (queried h) (positive h) (edges n \ queried h) s v A))) ≤
      (n:ℝ)/2+(2/Real.sqrt n)*(∑ v, |score (weight Sym2.inf Sym2.sup (fun w => decide (w∈s)) v) h|)
        + 2*(h.length:ℝ)/n := by
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun v _ => vertex_mean hn (queried h) (positive h) hq s v)
  apply H.trans_eq
  have corr (v : Fin n) : ((exposed (queried h) (positive h) s v).natAbs : ℝ) =
      |score (weight Sym2.inf Sym2.sup (fun w => decide (w∈s)) v) h| := by
    rw [←transcript_score h hv hq s v]
    rw [Nat.cast_natAbs,Int.cast_abs]
  have incidence : (∑ v, ((star (queried h) v).card:ℝ)) = 2*(h.length:ℝ) := by
    exact_mod_cast (incidence_sum (queried h) hq).trans (by rw [queried_card h hv])
  simp_rw [corr]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,←Finset.sum_div,incidence]
  simp

#print axioms total
end Green91ConditionalFriendlyMean
