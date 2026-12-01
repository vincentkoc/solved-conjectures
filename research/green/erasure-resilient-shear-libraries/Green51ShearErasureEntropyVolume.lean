import Green51BinomialModeBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Finite entropy bounds for the binary erasure ball -/

open scoped Pointwise

open Finset Real
open scoped BigOperators

namespace Green51ShearErasureCodes

def volume (n d : ℕ) : ℕ := ∑ j∈range (d+1),n.choose j

theorem volume_sandwich {n d : ℕ} (half : d≤n/2) :
    n.choose d≤volume n d ∧ volume n d≤(n+1)*n.choose d := by
  constructor
  · exact single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr (show d<d+1 by omega))
  · have inc (j : ℕ) (h : j≤d) : n.choose j≤n.choose d := by
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
    calc
      _ ≤ ∑ _j∈range (d+1),n.choose d := sum_le_sum fun j hj => inc j (by have := mem_range.mp hj;omega)
      _ ≤ _ := by simp;gcongr;omega

noncomputable def tilt (n d : ℕ) : ℝ :=
  (n:ℝ)^n/((d:ℝ)^d*((n-d:ℕ):ℝ)^(n-d))

theorem tilted_volume {n d : ℕ} (positive : 0<d) (room : d<n) (half : d≤n/2) :
    tilt n d≤(n+1:ℝ)*volume n d ∧ (volume n d:ℝ)≤(n+1:ℝ)*tilt n d := by
  have pd : 0<(d:ℝ) := by exact_mod_cast positive
  have pg : 0<((n-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt room
  have factor : 0<(d:ℝ)^d*((n-d:ℕ):ℝ)^(n-d) := by positivity
  obtain ⟨a,b⟩ := peak_bounds n d room
  obtain ⟨lo,hi⟩ := volume_sandwich half
  have upper : (n.choose d:ℝ)≤tilt n d := by
    apply (le_div_iff₀ factor).2
    rw [mul_comm]
    exact_mod_cast a
  have lower : tilt n d≤(n+1:ℝ)*n.choose d := by
    apply (div_le_iff₀ factor).2
    have h : (n:ℝ)^n≤(n+1:ℝ)*((d:ℝ)^d*((n-d:ℕ):ℝ)^(n-d)*n.choose d) := by exact_mod_cast b
    nlinarith only [h]
  constructor
  · exact lower.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lo) (by positivity))
  · calc
      _ ≤ (n+1:ℝ)*n.choose d := by exact_mod_cast hi
      _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)

theorem tilt_entropy {n d : ℕ} (positive : 0<d) (room : d<n) :
    log (tilt n d)=(n:ℝ)*binEntropy ((d:ℝ)/n) := by
  have pn : 0<(n:ℝ) := by exact_mod_cast (positive.trans room)
  have pd : 0<(d:ℝ) := by exact_mod_cast positive
  have pg : 0<((n-d:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt room
  have h : 1-(d:ℝ)/n=((n-d:ℕ):ℝ)/n := by rw [Nat.cast_sub room.le];field_simp
  rw [tilt,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  simp only [log_pow,binEntropy,h,log_inv,log_div pd.ne' pn.ne',log_div pg.ne' pn.ne']
  rw [Nat.cast_sub room.le]
  field_simp
  ring

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.volume
#print axioms Green51ShearErasureCodes.volume_sandwich
#print axioms Green51ShearErasureCodes.tilt
#print axioms Green51ShearErasureCodes.tilted_volume
#print axioms Green51ShearErasureCodes.tilt_entropy
