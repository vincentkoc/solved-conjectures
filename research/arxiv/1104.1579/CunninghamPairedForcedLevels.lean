import CunninghamPairedDivisorLevels

/-! Every complete period of a primitive root forces a prime-power divisor
on at least one of the two orbits. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

private theorem unit_phase {m : ℕ} [NeZero m] (two : IsUnit (2:ZMod m))
    (full : orderOf (2:ZMod m)=m.totient) {a : ZMod m} (unit : IsUnit a) :
    ∃ r < m.totient, ∀ j : ℕ, (2:ZMod m)^(j*m.totient+r)*a=1 := by
  let g := two.unit
  have ord : orderOf g=m.totient := by
    rw [←orderOf_units];simpa [g] using full
  have top : Subgroup.zpowers g=⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,ord,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  have mem : unit.unit⁻¹∈Subgroup.zpowers g := by rw [top];trivial
  obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp ((isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.mp mem)
  have phase : (2:ZMod m)^r*a=1 := by
    have e := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)*a) eq
    simpa [g] using e.trans (by simp)
  refine ⟨r,ord ▸ mem_range.mp hr,fun j => ?_⟩
  rw [pow_add,Nat.mul_comm j,pow_mul,←full,pow_orderOf_eq_one,one_pow,one_mul,phase]

theorem forced_level {q e x : ℕ} (prime : q.Prime) (odd : 2 < q) (ep : 0 < e)
    (xp : 0 < x) (full : orderOf (2:ZMod (q^e))=(q^e).totient) (k : ℕ) :
    k/(q^e).totient ≤ levelHits (q^e) k x := by
  let : NeZero (q^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  have two : IsUnit (2:ZMod (q^e)) := by
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) prime ep).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  by_cases d : q∣x+1
  · have nd : ¬q∣x-1 := by
      intro h
      have diff := Nat.dvd_sub d h
      rw [show x+1-(x-1)=2 by omega] at diff
      exact Nat.not_dvd_of_pos_of_lt (by decide) odd diff
    have u := (ZMod.isUnit_natCast_iff_not_dvd_pow prime ep).mpr nd
    rw [Nat.cast_sub (by omega : 1≤x),Nat.cast_one] at u
    obtain ⟨r,hr,hit⟩ := unit_phase two full u.neg
    have lower := floor_le_hits (k:=k) hr (fun i => q^e∣secondKindTerm x i) (fun j => by
      rw [←ZMod.natCast_eq_zero_iff,second_mod xp]
      have h := hit j
      rw [mul_neg] at h
      linear_combination -h)
    exact lower.trans (Nat.le_add_left ..)
  · have u := (ZMod.isUnit_natCast_iff_not_dvd_pow prime ep).mpr d
    rw [Nat.cast_add,Nat.cast_one] at u
    obtain ⟨r,hr,hit⟩ := unit_phase two full u
    have lower := floor_le_hits (k:=k) hr (fun i => q^e∣firstKindTerm x i) (fun j => by
      rw [←ZMod.natCast_eq_zero_iff,first_mod,sub_eq_zero];exact hit j)
    exact lower.trans (Nat.le_add_right ..)

#print axioms forced_level
end CunninghamChain.PairedFixedDivisor
