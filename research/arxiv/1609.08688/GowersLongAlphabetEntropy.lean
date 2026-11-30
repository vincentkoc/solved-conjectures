import GowersLongCenteredProducts
import GowersLongRepeatedWords
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

/-! # Lower bound on the mass sum of a finite alphabet -/

open Finset Real
namespace Arxiv.«1609.08688».TypeClasses

theorem alphabet_bound {k n : ℕ} (v : Fin k → Fin n) (hn : 0 < n) :
    (k:ℝ)*log ((k:ℝ)/n) ≤ massSum (occurrences v) := by
  let f (a : Fin n) := (occurrences v a:ℝ)
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have add : ∑ a, f a = (k:ℝ) := by
    dsimp [f]
    exact_mod_cast total_occurrences v
  have one : (∑ _ : Fin n, (n:ℝ)⁻¹) = 1 := by simp [pos.ne']
  have h := Real.convexOn_mul_log.map_sum_le (t:=univ) (w:=fun _ : Fin n => (n:ℝ)⁻¹)
    (p:=f) (fun _ _ => inv_nonneg.mpr pos.le) one (fun a _ => show (0:ℝ) ≤ (occurrences v a:ℝ) from Nat.cast_nonneg _)
  simp only [smul_eq_mul,← div_eq_inv_mul,← sum_div,add] at h
  have hh := mul_le_mul_of_nonneg_left h pos.le
  change (k:ℝ)*log ((k:ℝ)/n) ≤ ∑ a, f a * log (f a)
  calc
    _ = n*((k/n:ℝ)*log ((k:ℝ)/n)) := by field_simp
    _ ≤ (n:ℝ)*((∑ a, f a * log (f a))/n) := hh
    _ = ∑ a, f a * log (f a) := by field_simp

theorem uniform_mass (k : ℕ) : massSum (occurrences (id : Fin k → Fin k)) = 0 := by
  have one (a : Fin k) : occurrences (id : Fin k → Fin k) a = 1 := by
    simp [occurrences]
  simp [massSum,one,logMass]

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.alphabet_bound
#print axioms Arxiv.«1609.08688».TypeClasses.uniform_mass
