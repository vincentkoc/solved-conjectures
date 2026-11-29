import Erdos722BinaryFrameCounts
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Normalizing factors for counts of binary frames -/

namespace Erdos722.SlopeLimit
open Finset Filter Topology SlopeCensus
noncomputable section

/-- Finite products of the binary full-rank probabilities. -/
def phi : ℕ → ℝ
  | 0 => 1
  | n+1 => phi n * (1-(1/2:ℝ)^(n+1))

theorem phi_bounds (n : ℕ) : 0<phi n ∧ phi n≤1 := by
  induction n with
  | zero => norm_num [phi]
  | succ n ih =>
    have cap : (1/2:ℝ)^(n+1)<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hn : 0≤(1/2:ℝ)^(n+1) := by positivity
    exact ⟨mul_pos ih.1 (by linarith), (mul_le_of_le_one_right ih.1.le (by linarith)).trans ih.2⟩

theorem phi_lower (n : ℕ) : 1/4≤phi n := by
  have lower (m : ℕ) : 1/4+(1/4:ℝ)*(1/2:ℝ)^m≤phi (m+1) := by
    induction m with
    | zero => norm_num [phi]
    | succ m ih =>
      change _ ≤ phi (m+1) * (1-(1/2:ℝ)^(m+1+1))
      have cap : (1/2:ℝ)^m≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have pos : 0≤(1/2:ℝ)^m := by positivity
      simp only [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr cap) pos,
        mul_nonneg (sub_nonneg.mpr ih) (show 0≤1-(1/2:ℝ)^m*(1/2)*(1/2) by linarith)]
  cases n with
  | zero => norm_num [phi]
  | succ n => exact le_trans (le_add_of_nonneg_right (by positivity)) (lower n)

theorem phi_antitone : Antitone phi := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 0≤(1/2:ℝ)^(n+1) := by positivity
  exact mul_le_of_le_one_right (phi_bounds n).1.le (sub_le_self _ h)

def phiLimit := ⨅ n, phi n

theorem phi_tendsto : Tendsto phi atTop (𝓝 phiLimit) :=
  tendsto_atTop_ciInf phi_antitone ⟨1/4,fun _ ⟨n,e⟩ => e ▸ phi_lower n⟩

theorem phiLimit_pos : 0<phiLimit := by
  have h : (1/4:ℝ)≤phiLimit := le_ciInf (fun n => phi_lower n)
  linarith

theorem frame_shift (n k : ℕ) :
    frameCount (n+1) (k+1)=(2^(n+1)-1)*(2^k*frameCount n k) := by
  rw [frameCount,Fin.prod_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ]
  have step (i : Fin k) : 2^(n+1)-2^(i.val+1)=2*(2^n-2^i.val) := by
    simp only [pow_succ]
    rw [Nat.mul_comm 2 (2^n-2^i.val),Nat.sub_mul]
  simp only [step,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem frame_real (s k : ℕ) : (frameCount (s+k) k : ℝ) * phi s =
    (2:ℝ)^((s+k)*k)*phi (s+k) := by
  induction k with
  | zero => simp [frameCount]
  | succ k ih =>
    rw [show s+(k+1)=s+k+1 by omega,frame_shift]
    have le : 1≤(2:ℕ)^(s+k+1) := Nat.one_le_pow _ _ (by decide)
    push_cast [Nat.cast_sub le]
    rw [show (2:ℝ)^((s+k+1)*(k+1))=2^((s+k)*k)*2^k*2^(s+k+1) by
      rw [←pow_add,←pow_add];congr 1;ring]
    change _ = _ * (phi (s+k)*(1-(1/2:ℝ)^(s+k+1)))
    rw [show (1/2:ℝ)^(s+k+1)=1/2^(s+k+1) by rw [div_pow,one_pow]]
    have two : (2:ℝ)^(s+k+1) ≠ 0 := by positivity
    rw [show ((2:ℝ)^(s+k+1)-1)*(2^k*(frameCount (s+k) k:ℝ))*phi s =
      ((2:ℝ)^(s+k+1)-1)*2^k*((frameCount (s+k) k:ℝ)*phi s) by ring,ih]
    field_simp

theorem basis_real (k : ℕ) : (basisCount k : ℝ)=(2:ℝ)^(k*k)*phi k := by
  simpa [basisCount,phi] using frame_real 0 k

#print axioms phi_tendsto
#print axioms frame_real

end
end Erdos722.SlopeLimit