import Erdos478JointSpacingCertificate
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Harmonic sum bound for the certificate over all normalized gap shapes -/
namespace Erdos478.PrimeSpacing
open Finset Real
noncomputable section

private theorem logProduct (I : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i∈I,0<f i) :
    log (∏ i∈I,f i : ℕ)=∑ i∈I,log (f i) := by
  rw [Nat.cast_prod,Real.log_prod]
  exact fun i hi => (Nat.cast_pos.mpr (h i hi)).ne'

private def row (M k l : ℕ) := ∏ t∈range (M/(k*l)^2), factor k l t
private def slab (M k : ℕ) := ∏ l∈Icc 1 M,row M k l

private theorem row_pos (M : ℕ) {k l : ℕ} (hk : 0<k) (hl : 0<l) : 0<row M k l :=
  prod_pos fun _ _ => factor_pos hk hl _

private theorem row_log {M k l : ℕ} (hk : k∈Icc 1 M) (hl : l∈Icc 1 M) :
    log (row M k l)≤(M:ℝ)*log (2*(M:ℝ)+2)*(k:ℝ)⁻¹*(l:ℝ)⁻¹ := by
  obtain ⟨kp,km⟩ := mem_Icc.mp hk
  obtain ⟨lp,lm⟩ := mem_Icc.mp hl
  let N := M/(k*l)^2
  let u : ℝ := (k:ℝ)*l
  let L := log (2*(M:ℝ)+2)
  have each (t : ℕ) (ht : t∈range N) : log (factor k l t)≤u*L := by
    have tm : t≤M := (mem_range.mp ht).le.trans (Nat.div_le_self ..)
    have h := factor_le_product_bound kp lp (by omega : k≤2*M) (by omega : t+l≤2*M)
    have hh : (factor k l t:ℝ)≤((2*M+2:ℕ):ℝ)^(k*l) := by exact_mod_cast h
    have pos : 0<(factor k l t:ℝ) := Nat.cast_pos.mpr (factor_pos kp lp _)
    simpa only [u,L,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using Real.log_le_log pos hh
  have rows := sum_le_sum each
  rw [sum_const,card_range,nsmul_eq_mul] at rows
  have up : 0<u := mul_pos (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr lp)
  have div : (N:ℝ)*u^2≤M := by
    dsimp [u]
    exact_mod_cast Nat.div_mul_le_self M ((k*l)^2)
  have mass : (N:ℝ)*u≤(M:ℝ)/u := (le_div_iff₀ up).mpr (by nlinarith only [div])
  have ln : 0≤L := by apply log_nonneg;linarith [Nat.cast_nonneg (α:=ℝ) M]
  rw [row,logProduct _ _ (fun t _ => factor_pos kp lp t)]
  calc
    _≤(N:ℝ)*(u*L) := rows
    _≤((M:ℝ)/u)*L := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right mass ln
    _=_ := by simp only [u,L,div_eq_mul_inv,mul_inv_rev];ring

def jointBudget (M : ℕ) := (M:ℝ)*log (2*(M:ℝ)+2)*(1+log M)^2

/-- Summing floor(M/(kl)^2) times the individual resultant cost kl gives a
product of two harmonic sums, including arbitrarily unequal gap lengths. -/
theorem joint_log (M : ℕ) : log (jointCertificate M)≤jointBudget M := by
  let I := Icc 1 M
  let C := (M:ℝ)*log (2*(M:ℝ)+2)
  let H := ∑ i∈I,(i:ℝ)⁻¹
  have slab_pos (k : ℕ) (hk : k∈I) : 0<slab M k :=
    prod_pos fun _ hl => row_pos _ (mem_Icc.mp hk).1 (mem_Icc.mp hl).1
  have each (k : ℕ) (hk : k∈I) : log (slab M k) ≤ C*(k:ℝ)⁻¹*H := by
    rw [slab,logProduct _ _ (fun _ hl => row_pos _ (mem_Icc.mp hk).1 (mem_Icc.mp hl).1)]
    change _≤_*∑ i∈I,(i:ℝ)⁻¹
    rw [mul_sum]
    exact sum_le_sum fun _ hl => row_log hk hl
  have h := sum_le_sum each
  rw [←sum_mul,←mul_sum] at h
  have harmonic : H≤1+log M := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log M
  have cc : 0≤C := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M]))
  have hh : 0≤H := sum_nonneg fun _ _ => by positivity
  change log (∏ k∈I,slab M k : ℕ)≤C*(1+log M)^2
  rw [logProduct I _ slab_pos]
  exact h.trans (by rw [mul_assoc,←pow_two];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh harmonic 2) cc)

#print axioms jointBudget
#print axioms joint_log
end
end Erdos478.PrimeSpacing
