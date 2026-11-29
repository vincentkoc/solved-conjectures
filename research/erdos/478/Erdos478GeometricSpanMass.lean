import Erdos478EndpointValuationBudget

/-! A fixed width and geometrically weighted span levels cost one logarithm. -/
namespace Erdos478.MaximalWindows
open Finset Real EndpointSpacing
noncomputable section

def levelMass (p j r : ℕ) : ℝ := ((endpointCert (2*2^j) r).factorization p:ℝ)/(2:ℝ)^j

def spanMass (p B r : ℕ) := ∑ j∈range (Nat.log 2 B+1),levelMass p j r

theorem level_nonneg (p j r : ℕ) : 0≤levelMass p j r := by unfold levelMass;positivity

theorem span_nonneg (p B r : ℕ) : 0≤spanMass p B r := sum_nonneg fun j _ => level_nonneg p j r

theorem level_le {H B : ℕ} (h : H≤B) (p r : ℕ) : levelMass p (Nat.log 2 H) r≤spanMass p B r :=
  single_le_sum (fun j _ => level_nonneg p j r) (mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h)))

theorem level_budget (P : Finset ℕ) (j : ℕ) {r : ℕ} (pos : 0<r) :
    ∑ p∈P,levelMass p j r*log p≤72*(r:ℝ)^3*(2:ℝ)^j*log (2*(2:ℝ)^j+1) := by
  let h := 2*2^j
  have raw := (PrimeSpacing.valuation_log_le P (endpointCert h r)).trans (endpoint_log (h:=h) (by dsimp [h];positivity) pos)
  have e (p : ℕ) : levelMass p j r*log p=(((endpointCert h r).factorization p:ℝ)*log p)/(2:ℝ)^j := by
    dsimp only [levelMass,h];ring
  simp_rw [e]
  rw [←sum_div,div_le_iff₀ (by positivity)]
  apply raw.trans_eq
  dsimp only [h];push_cast;ring

theorem span_budget (P : Finset ℕ) {B r : ℕ} (bp : 0<B) (rp : 0<r) :
    ∑ p∈P,spanMass p B r*log p≤144*B*(r:ℝ)^3*log (2*(B:ℝ)+1) := by
  let J := Nat.log 2 B
  have bound : (2:ℝ)^J≤B := by exact_mod_cast Nat.pow_log_le_self 2 bp.ne'
  have per (j : ℕ) (h : j∈range (J+1)) :
      ∑ p∈P,levelMass p j r*log p≤(72*(r:ℝ)^3*log (2*(B:ℝ)+1))*(2:ℝ)^j := by
    have jj := mem_range.mp h
    have x : (2:ℝ)^j≤B := (pow_le_pow_right₀ (by norm_num) (by omega : j≤J)).trans bound
    have le := log_le_log (by positivity : 0<2*(2:ℝ)^j+1) (by linarith : 2*(2:ℝ)^j+1≤2*B+1)
    exact (level_budget P j rp).trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))
  have geom (n : ℕ) : (∑ j∈range n,(2:ℝ)^j)=(2:ℝ)^n-1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ];ring
  unfold spanMass
  simp_rw [sum_mul]
  rw [sum_comm]
  apply (sum_le_sum per).trans
  rw [←mul_sum,geom,pow_succ (2:ℝ) J]
  have pos : 0≤72*(r:ℝ)^3*log (2*(B:ℝ)+1) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) B]))
  have b := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ)^J*2-1≤2*B) pos
  linarith only [b]

#print axioms levelMass
#print axioms spanMass
#print axioms level_nonneg
#print axioms span_nonneg
#print axioms level_le
#print axioms level_budget
#print axioms span_budget
end
end Erdos478.MaximalWindows