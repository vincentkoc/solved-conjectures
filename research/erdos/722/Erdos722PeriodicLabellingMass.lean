import Erdos722SmallPeriodicSizes
import Erdos722TwoBlockHitBound

/-! Count labellings that can create a periodic three- or five-element
free part. The bound covers all nonidentity translations at once. -/
namespace Erdos722.CyclicPacking
open Finset Equiv BlockRefinements
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem periodic_labelling_mass {q : ℕ} (A : Finset (ZMod N)) (size : A.card=q) :
    N.choose q * (blockHit (torsionRows q) A).card * q ≤ N.factorial*N := by
  have eq := blockHit_count (torsionRows (N:=N) q) (fun C hC => (mem_filter.mp hC).2) size
  simp only [ZMod.card,Fintype.card_perm] at eq
  rw [eq,mul_assoc]
  exact Nat.mul_le_mul_left _ (torsion_row_capacity q)

theorem periodic_labelling_probability {q : ℕ} (A : Finset (ZMod N)) (size : A.card=q) (pos : 0<q) :
    ((blockHit (torsionRows q) A).card:ℝ) ≤ (N:ℝ)/((q:ℝ)*(N.choose q:ℝ))*N.factorial := by
  have fits : q≤N := by simpa only [size,ZMod.card] using card_le_univ A
  have cpos := Nat.choose_pos fits
  have b : (N.choose q:ℝ)*(blockHit (torsionRows q) A).card*q ≤ (N.factorial:ℝ)*N := by
    exact_mod_cast periodic_labelling_mass A size
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [b,show (N:ℝ)*N.factorial=N.factorial*N by ring]

#print axioms periodic_labelling_mass
#print axioms periodic_labelling_probability
end
end Erdos722.CyclicPacking
