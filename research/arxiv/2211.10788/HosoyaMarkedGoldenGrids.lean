import HosoyaGoldenRotationSpacing
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! A reduced rational grid adapted to the golden step after an arbitrary sieve modulus. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real

theorem marked_golden_grid {D Q : ℕ} (dp : 0<D) (qp : 0<Q) :
    ∃ r : ℚ, r.den≤Q ∧ Q+1≤(3*D+1)*r.den ∧
      ∀ v : ℕ,v≤r.den → |(goldenRatio*D)*(v:ℝ)-(r:ℝ)*v| ≤1/(r.den:ℝ) := by
  let x : ℝ := goldenRatio*D
  obtain ⟨r,er,size⟩ := exists_rat_abs_sub_le_and_den_le x qp
  have pos : 0<(r.den:ℝ) := by exact_mod_cast r.pos
  have height : 0<(Q:ℝ)+1 := by positivity
  have app : |x*(r.den:ℝ)-(r.num:ℝ)| *((Q:ℝ)+1)≤1 := by
    have id : x*(r.den:ℝ)-(r.num:ℝ)=(x-(r:ℝ))*r.den := by
      rw [Rat.cast_def]
      field_simp
    rw [id,abs_mul,abs_of_pos pos]
    have e := (le_div_iff₀ (mul_pos height pos)).mp er
    nlinarith only [e]
  have sep := scaled_spacing (k:=D) (M:=1) (h:=r.den) dp (by decide) r.pos 0
  simp only [angle,Int.cast_zero,add_zero,Nat.cast_one,div_one,one_mul] at sep
  change 1≤ |x*r.den-round (x*r.den)| *(3*(D:ℝ)+1)*r.den at sep
  have near := mul_le_mul_of_nonneg_right (round_le (x*r.den) r.num) height.le
  have a := mul_le_mul_of_nonneg_right sep height.le
  have b := mul_le_mul_of_nonneg_right (near.trans app) (show 0≤(3*(D:ℝ)+1)*r.den by positivity)
  have bound : (Q:ℝ)+1≤(3*(D:ℝ)+1)*r.den := by nlinarith only [a,b]
  refine ⟨r,size,by exact_mod_cast bound,?_⟩
  intro v small
  change |x*(v:ℝ)-(r:ℝ)*v| ≤_
  rw [←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)]
  have vh : (v:ℝ)≤(Q:ℝ)+1 := by exact_mod_cast ((small.trans size).trans (Nat.le_succ _))
  calc _ ≤ (1/(((Q:ℝ)+1)*r.den))*((Q:ℝ)+1) :=
        mul_le_mul er vh (Nat.cast_nonneg _) (by positivity)
       _ = _ := by field_simp

#print axioms marked_golden_grid
end Arxiv.«2211.10788».PrimeRotation
