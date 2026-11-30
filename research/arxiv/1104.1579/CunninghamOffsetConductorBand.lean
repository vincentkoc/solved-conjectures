import CunninghamOffsetIncidenceSurvivor

/-! An explicit sublinear transition band for the offset fixed divisor. -/
namespace CunninghamChain.ShiftedDivisor
open Finset
open scoped Classical
noncomputable section

def bandWidth (k : ℕ) := ((2*k)^3).sqrt.sqrt+1
def bandEnd (k : ℕ) := k+2*bandWidth k

theorem fourth_power_bound (k : ℕ) : (2*k)^3<(bandWidth k)^4 := by
  have h : ((2*k)^3).sqrt < (bandWidth k)^2 :=
    Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  simpa only [←pow_mul] using Nat.sqrt_lt'.mp h

theorem outside_band {k q : ℕ} (pr : q.Prime) (above : bandEnd k≤q) (h : ℕ) :
    localExponent h k q=0 := by
  by_cases large : 2*k<q
  · exact outside_support pr large
  · have odd : 2<q := by
      have width : 0<bandWidth k := Nat.succ_pos _
      unfold bandEnd at above
      omega
    exact incidence_exponent_zero pr odd above ((Nat.pow_le_pow_left (by omega : q≤2*k) 3).trans_lt
      (fourth_power_bound k)) h

def conductorPrimes (x : ℕ) := x.primesLE.filter fun q => 2<q ∧ orderOf (2:ZMod q)=q-1
def centerProduct (x : ℕ) := 2*∏ q∈conductorPrimes x,q

theorem conductor_spec {x q : ℕ} : q∈conductorPrimes x ↔ q≤x ∧ q.Prime ∧ 2<q ∧ orderOf (2:ZMod q)=q-1 := by
  simp [conductorPrimes,Nat.mem_primesLE,and_assoc]

theorem center_two_le (x : ℕ) : 2≤centerProduct x := by
  have pos : 0<∏ q∈conductorPrimes x,q := prod_pos fun _ h => (conductor_spec.mp h).2.1.pos
  unfold centerProduct
  omega

theorem long_conductor_forced {k q h : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (long : q-1≤k) (one : offsetDivisor h k=1) :
    q∣h+2 := by
  have exp := divisor_valuation h k pr
  rw [one,Nat.factorization_one] at exp
  change 0=localExponent h k q at exp
  by_contra bad
  have nz : (h:ZMod q)+2≠0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (h+2) q).not.mpr bad
  have hit : 0<(phaseIndex q h+k)/(q-1) := Nat.div_pos (by omega) (by omega)
  by_cases lift : orderOf (2:ZMod (q^2))=q-1 <;>
    simp [localExponent,show k≠0 by omega,show q≠2 by omega,full,nz,
      not_lt.mpr long,PairedFixedDivisor.exponent,lift] at exp <;> omega

#print axioms outside_band
#print axioms long_conductor_forced
end
end CunninghamChain.ShiftedDivisor
