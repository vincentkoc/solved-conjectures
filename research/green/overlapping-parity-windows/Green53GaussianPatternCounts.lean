import Green53OverlappingWindowLaws
import Green53RepeatedFrameIncidence

/-! # Counting prescribed translates after sparse-column Hamming constraints and erasures -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem pattern_card {n:ℕ} (hn:0<n) (b:I → V (Fin n) ≃ₗ[F] V (Fin n)) (c:I → V (Fin n))
    (p:P → V (Fin n)) (R:ℕ) (a:ℝ) (room : 2*(R:ℝ)+a*Real.sqrt n≤n) :
    (univ.filter (fun x:V (Fin n) => ∀ e:P×I,
      ((n:ℝ)-2*(hammingDist (b e.2 x) (c e.2+b e.2 (p e.1)):ℕ))/Real.sqrt n<a)).card ≤
    (univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈outside b c R)).card := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun u => (outside_mem b c R (x+p u)).mpr (fun i => ?_)⟩
  have dist := (mem_filter.mp hx).2 (u,i)
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))] at dist
  rw [map_add,translate_distance]
  have result : (R:ℝ)<(hammingDist (b i x) (c i+b i (p u)):ℝ) := by
    change (n:ℝ)-2*(hammingDist (b i x) (c i+b i (p u)):ℝ)<a*Real.sqrt n at dist
    linarith
  exact_mod_cast result

theorem pattern_frequency (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n)) (c : (n:ℕ) → I → V (Fin n))
    (p : (n:ℕ) → P → V (Fin n)) (T : (n:ℕ) → Finset (V (Fin n))) (R D : ℕ → ℕ)
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop, η≤((univ.filter (fun x:V (Fin n) =>
      ∀ u,x+p n u∈outside (b n) (c n) (R n) \ T n)).card:ℝ)/(2:ℝ)^n := by
  let B := fun (n:ℕ) (e:P×I) => b n e.2
  let C := fun (n:ℕ) (e:P×I) => c n e.2+b n e.2 (p n e.1)
  let E := fun n => Fintype.card P*D n
  have sp : Tendsto (fun n:ℕ => (E n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
    simpa only [E,Nat.cast_mul,mul_div_assoc,mul_zero] using sparse.const_mul (Fintype.card P:ℝ)
  have inc : ∀ᶠ n in atTop, ∀ j:Fin n,(univ.filter (fun e:(P×I)×Fin n => B n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤E n := by
    filter_upwards [incidence] with n hn j
    dsimp only [B,E]
    have eqdec : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
    have rep := repeat_degree (P:=P) (b n) j
    rw [eqdec] at rep
    exact rep.le.trans (Nat.mul_le_mul_left _ (hn j))
  obtain ⟨η,hη,many⟩ := overlapping_windows B C E sp inc (fun _ => a) (fun _ => ap)
  have small : Tendsto (fun n => ((Fintype.card P:ℝ)*(T n).card)/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using erased.const_mul (Fintype.card P:ℝ)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [many,room,eventually_gt_atTop 0,small.eventually_lt_const (half_pos hη)] with n good space hn loss
  have eqdec : (fun a b : Fin n => Classical.propDecidable (a=b))=instDecidableEqFin n := Subsingleton.elim _ _
  have erase := counted_erasures (b n) (c n) (R n) (p n) (T n)
  rw [eqdec] at erase
  have fin := (pattern_card hn (b n) (c n) (p n) (R n) a space).trans erase
  have count := Nat.cast_le (α:=ℝ).mpr fin
  push_cast at count
  have den : 0<(2:ℝ)^n := by positivity
  dsimp only [B,C] at good
  rw [le_div_iff₀ den] at good ⊢
  rw [div_lt_iff₀ den] at loss
  linarith
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.pattern_card
#print axioms Green53CorrelatedReadings.pattern_frequency
