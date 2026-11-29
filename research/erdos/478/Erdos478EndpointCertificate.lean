import Erdos478LocalizedGapResultant
import Erdos478SignaturePowers

/-! An integer certificate for collisions close at both endpoints. -/
namespace Erdos478.EndpointSpacing
open Finset PrimeSpacing
open scoped Classical
noncomputable section

def closeConfigs (h r : ℕ) : Finset (Config h r) := univ.filter fun c =>
  let k := c.1.val+1
  let l := c.2.1.val+1
  let t := c.2.2.val
  t+l≤h ∧ k≤t+l+r ∧ t+l≤k+r

theorem close_config_count (h r : ℕ) : (closeConfigs h r).card≤h*(r+1)*(2*r+1) := by
  let enc (x : closeConfigs h r) : (Fin h × Fin (r+1)) × Fin (2*r+1) :=
    ((x.val.1,x.val.2.2),⟨x.val.2.2.val+(x.val.2.1.val+1)+r-(x.val.1.val+1),by
      have b := (mem_filter.mp x.prop).2
      dsimp only at b
      omega⟩)
  have inj : Function.Injective enc := by
    intro x y eq
    have h₁ := congrArg (fun v : (Fin h × Fin (r+1)) × Fin (2*r+1) => v.1.1.val) eq
    have h₂ := congrArg (fun v : (Fin h × Fin (r+1)) × Fin (2*r+1) => v.1.2.val) eq
    have h₃ := congrArg (fun v : (Fin h × Fin (r+1)) × Fin (2*r+1) => v.2.val) eq
    have bx := (mem_filter.mp x.prop).2
    have by' := (mem_filter.mp y.prop).2
    dsimp only [enc] at h₁ h₂ h₃
    dsimp only at bx by'
    exact Subtype.ext (Prod.ext (Fin.ext h₁) (Prod.ext (Fin.ext (by omega)) (Fin.ext h₂)))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective enc inj

def endpointCert (h r : ℕ) : ℕ := ∏ c∈closeConfigs h r,factor (c.1.val+1) (c.2.1.val+1) c.2.2.val

theorem endpointCert_pos (h r : ℕ) : 0<endpointCert h r :=
  Finset.prod_pos fun _ _ => factor_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) _

theorem endpointCert_bound (h r : ℕ) :
    endpointCert h r ≤ (2*(h+1)^(2*r))^(h*(h*(r+1)*(2*r+1))) := by
  let B := 2*(h+1)^(2*r)
  have hB : 1≤B := Nat.succ_le_of_lt (by dsimp [B];positivity : 0<B)
  have single (c : Config h r) (hc : c∈closeConfigs h r) :
      factor (c.1.val+1) (c.2.1.val+1) c.2.2.val ≤ B^h := by
    obtain ⟨endpt,left,right⟩ := (mem_filter.mp hc).2
    have hk : c.1.val+1≤h := c.1.isLt
    have ht : c.2.2.val≤r := Nat.le_of_lt_succ c.2.2.isLt
    unfold factor
    split
    · exact Nat.one_le_pow _ _ hB
    · exact (localized_resultant (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hk endpt ht left right).trans
        (Nat.pow_le_pow_right hB hk)
  calc
    endpointCert h r ≤ ∏ _c∈closeConfigs h r,B^h := Finset.prod_le_prod' single
    _ ≤ _ := by
      rw [prod_const,←pow_mul]
      exact Nat.pow_le_pow_right hB (Nat.mul_le_mul_left h (close_config_count h r))

def closeMass (p h r : ℕ) := ∑ c∈closeConfigs h r,
  (signatureStarts p (c.1.val+1) (c.2.1.val+1) c.2.2.val).card

theorem closeMass_power {p : ℕ} (hp : p.Prime) (h r : ℕ) :
    p^closeMass p h r ∣ endpointCert h r := by
  unfold closeMass endpointCert
  rw [←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro c _
  exact signature_power hp (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) _

#print axioms close_config_count
#print axioms endpointCert_bound
#print axioms closeMass_power
end
end Erdos478.EndpointSpacing
