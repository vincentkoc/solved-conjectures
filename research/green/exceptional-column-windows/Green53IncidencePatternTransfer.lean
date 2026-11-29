import Green53ExceptionalColumnWindows
import Green53GaussianPatternCounts

/-! # Uniform translate counts in the presence of exceptional input columns -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53CorrelatedReadings (repeat_degree counted_erasures pattern_card)
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem exceptional_patterns (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R D : ℕ → ℕ) (L:(n:ℕ) → Finset (Fin n))
    (little:Tendsto (fun n:ℕ => (((L n)ᶜ : Finset (Fin n)).card:ℝ)/n) atTop (𝓝 0))
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j∈L n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop, ∀ (c:I → V (Fin n)) (p:P → V (Fin n)),
      η≤((univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈outside (b n) c (R n) \ T n)).card:ℝ)/(2:ℝ)^n := by
  classical
  let count (n:ℕ) (s:(I → V (Fin n))×(P → V (Fin n))) :=
    (univ.filter (fun x:V (Fin n) => ∀ u,x+s.2 u∈outside (b n) s.1 (R n) \ T n)).card
  have minimum (n:ℕ) : ∃ s, ∀ q,count n s≤count n q := by
    obtain ⟨s,_,hs⟩ := exists_min_image univ (count n) univ_nonempty
    exact ⟨s,fun q => hs q (mem_univ q)⟩
  choose s hs using minimum
  let B := fun (n:ℕ) (e:P×I) => b n e.2
  let C := fun (n:ℕ) (e:P×I) => (s n).1 e.2+b n e.2 ((s n).2 e.1)
  let E := fun n => Fintype.card P*D n
  have sp : Tendsto (fun n:ℕ => (E n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
    simpa only [E,Nat.cast_mul,mul_div_assoc,mul_zero] using sparse.const_mul (Fintype.card P:ℝ)
  have inc : ∀ᶠ n in atTop, ∀ j∈L n,(univ.filter (fun e:(P×I)×Fin n => B n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤E n := by
    filter_upwards [incidence] with n hn j hj
    dsimp only [B,E]
    have eqdec : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
    have rep := repeat_degree (P:=P) (b n) j
    rw [eqdec] at rep
    exact rep.le.trans (Nat.mul_le_mul_left _ (hn j hj))
  obtain ⟨η,hη,many⟩ := exceptional_windows B C L E little sp inc a ap
  have small : Tendsto (fun n => ((Fintype.card P:ℝ)*(T n).card)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using erased.const_mul (Fintype.card P:ℝ)
  have low : ∀ᶠ n in atTop,η/2≤(count n (s n):ℝ)/(2:ℝ)^n := by
    filter_upwards [many,room,eventually_gt_atTop 0,small.eventually_lt_const (half_pos hη)] with n good space hn loss
    have eqdec : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
    have erase := counted_erasures (b n) ((s n).1) (R n) ((s n).2) (T n)
    rw [eqdec] at erase
    have fin := (pattern_card hn (b n) ((s n).1) ((s n).2) (R n) a space).trans erase
    have pairs := Nat.cast_le (α:=ℝ).mpr fin
    push_cast at pairs
    have den : 0<(2:ℝ)^n := by positivity
    dsimp only [B,C] at good
    rw [le_div_iff₀ den] at good ⊢
    dsimp only [count]
    rw [div_lt_iff₀ den] at loss
    linarith
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [low] with n hn c p
  apply hn.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := hs n (c,p)
  exact_mod_cast e
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.exceptional_patterns
