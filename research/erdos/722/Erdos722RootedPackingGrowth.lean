import Erdos722FixedSubsystemPacking
import Erdos722FreePointDenominator

/-! Uniform growth of fixed-subsystem packings, including the critical case k=2t. -/
namespace Erdos722.SubsystemPacking
open Finset PrescribedPacking
noncomputable section

private theorem incidence_power (v t k r : ℕ) : incidenceNumber v t k r≤v^(t-r) :=
  (Nat.div_le_self ..).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

theorem scaled_incidence_charge {v u t k : ℕ} (room : 2*u≤v) (large : 4*k≤v)
    (gap : 2*t≤k) :
    (v:ℝ)^(k-2*t+1)*incidenceCharge v u t k ≤ t*packingFactor k := by
  unfold incidenceCharge
  rw [mul_sum]
  have term (r : ℕ) (hr : r<t) :
      (v:ℝ)^(k-2*t+1)*((u.choose r:ℝ)*incidenceNumber v t k (r+1)*incidenceNumber v t k r*
        (((v-u).choose (k-r):ℝ))⁻¹) ≤ packingFactor k := by
    have count := Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.choose_le_pow u r).trans (Nat.pow_le_pow_left (by omega : u≤v) r))
      (incidence_power v t k (r+1))) (incidence_power v t k r)
    have b := Nat.mul_le_mul_left (v^(k-2*t+1)) count
    rw [←pow_add,←pow_add,←pow_add,show k-2*t+1+(r+(t-(r+1))+(t-r))=k-r by omega] at b
    have lower := b.trans (free_denominator (b:=k-r) room large (Nat.sub_le ..))
    have den : 0<((v-u).choose (k-r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ den]
    exact_mod_cast lower
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range t) (fun r hr => term r (mem_range.mp hr))

theorem rooted_charge_small {v u t k r : ℕ} (room : 2*u≤v) (large : 4*k≤v)
    (gap : 2*t≤k) (hr : r<t) : 2*(((v-u).choose (k-r):ℝ))⁻¹<1 := by
  have d : 2≤k-r := by omega
  have lower : (k-r)+1≤(v-u).choose (k-r) := by
    apply le_trans _ (Nat.choose_le_choose (k-r) (show (k-r)+1≤v-u by omega))
    rw [Nat.choose_succ_self_right]
  have den : 0<((v-u).choose (k-r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [←div_eq_mul_inv,div_lt_iff₀ den,one_mul]
  exact_mod_cast (show 2<(v-u).choose (k-r) by omega)

/-- Uniform power-law lower bound for the size of a rooted packing, with an
explicit finite threshold. At k=2t it grows linearly in the ambient order. -/
theorem power_subsystem_packing {v t k : ℕ} {D : DesignFamily v} (design : D.IsBlockDesign t k)
    (tpos : 0<t) (gap : 2*t≤k) (U : Finset (Fin v)) (room : 2*U.card≤v) (large : 4*k≤v)
    (closed : ∀ A∈D, ¬A⊆U → (A∩U).card<t) (external : ∃ A∈D, ¬A⊆U)
    (m : ℕ) (cost : 8*k*m*t*packingFactor k≤v^(k-2*t+1)) :
    ∃ W : Finset (DesignFamily v),W.card=m+1 ∧ RootedPacking D U W t k := by
  apply fixed_subsystem_packing design (by omega) U closed external (fun _ hr => rooted_charge_small room large gap hr) m
  have scale := scaled_incidence_charge room large gap
  have limit : 8*(k:ℝ)*m*t*packingFactor k≤(v:ℝ)^(k-2*t+1) := by exact_mod_cast cost
  have vp : 0<(v:ℝ) := by exact_mod_cast (show 0<v by omega)
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^(k-2*t+1)) _ (pow_pos vp _)
  calc
    _ = (8*(k:ℝ)*m)*((v:ℝ)^(k-2*t+1)*incidenceCharge v U.card t k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)
    _ ≤ _ := by linarith only [limit]

#print axioms scaled_incidence_charge
#print axioms power_subsystem_packing
end
end Erdos722.SubsystemPacking
