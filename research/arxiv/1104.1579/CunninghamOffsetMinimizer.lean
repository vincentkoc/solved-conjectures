import CunninghamOffsetPhaseLower

/-! A unit seed with the exact shifted single-branch valuation. -/
namespace CunninghamChain.ShiftedDivisor
open PairedFixedDivisor

theorem normalized_minimizer {q : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (k : ℕ) :
    ∃ y : ℕ, 0<y ∧ (y:ZMod q)=1 ∧ (prefixProduct k y).factorization q=exponent k q := by
  have ne : q≠2 := by omega
  obtain flat|sq := square_order_dichotomy pr odd full
  · refine ⟨q+1,by omega,by simp,?_⟩
    simpa [exponent,ne,full,flat] using flat_value pr odd full flat k
  · have nf : orderOf (2:ZMod (q^2))≠q-1 := by
      rw [sq];nlinarith [Nat.sub_add_cancel (by omega : 1≤q)]
    exact ⟨1,by decide,by simp,by simpa [exponent,ne,full,nf] using ordinary_value pr odd full sq k⟩

theorem shifted_minimizer {q j : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (small : j<orderOf (2:ZMod q)) (k h : ℕ)
    (phase : (h:ZMod q)+2=2^j*2) :
    ∃ x : ℕ, 0<x ∧ (x:ZMod q)=1 ∧ (paired h k x).factorization q=exponent (j+k) q := by
  obtain ⟨y,yp,one,minimizes⟩ := normalized_minimizer pr odd full (j+k)
  let v := exponent (j+k) q
  change (prefixProduct (j+k) y).factorization q=v at minimizes
  let e := v+1
  have ep : 0<e := Nat.succ_pos _
  obtain ⟨x,xp,hx⟩ := positive_rep (pow_pos pr.pos e)
    ((2:ZMod (q^e))^j*coordinate true y-(h:ZMod (q^e))-1)
  have eq : coordinate (m:=q^e) true (x+h)=2^j*coordinate true y := by
    simp only [coordinate,if_true,Nat.cast_add] at hx ⊢
    rw [hx];ring
  let red := ZMod.castHom (dvd_pow_self q ep.ne') (ZMod q)
  have reduced : coordinate (m:=q) true (x+h)=2^j*coordinate true y := by
    simpa only [red,map_mul,map_pow,map_ofNat,reduce_coordinate] using congrArg red eq
  have act : coordinate (m:=q) true (x+h)=2^j*2 := by
    simpa only [coordinate,if_true,one,show (1:ZMod q)+1=2 by norm_num] using reduced
  have unit : (x:ZMod q)=1 := by
    simp only [coordinate,if_true,Nat.cast_add] at act
    linear_combination act - phase
  have pos : 0<x+h := by omega
  have low := phase_lower_bound pr odd pos small true act (k:=k)
  have high : ¬q^e∣branch true k (x+h) := by
    rw [phase_transfer pr ep pos yp one small true eq,pr.pow_dvd_iff_le_factorization
      (prefix_pos (j+k) yp).ne',minimizes]
    exact Nat.not_succ_le_self _
  rw [pr.pow_dvd_iff_le_factorization (branch_pos true k pos).ne'] at high
  have ord : 0<orderOf (2:ZMod q) := by omega
  have tail := (initial_units pr xp unit (j:=0) ord k).2
  refine ⟨x,xp,unit,?_⟩
  rw [paired,Nat.factorization_mul (branch_pos true k pos).ne' (branch_pos false k xp).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd tail,Nat.add_zero]
  change v ≤ _ at low
  change ¬v+1≤_ at high
  omega

#print axioms normalized_minimizer
#print axioms shifted_minimizer
end CunninghamChain.ShiftedDivisor
