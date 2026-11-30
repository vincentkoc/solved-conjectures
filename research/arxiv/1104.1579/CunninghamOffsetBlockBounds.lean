import CunninghamOffsetPhaseLower

/-! Comparing the valuations contributed by one or two active coordinates. -/
namespace CunninghamChain.ShiftedDivisor
open PairedFixedDivisor

theorem primitive_phase {q : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) {a : ZMod q} (nz : a≠0) :
    ∃ j < orderOf (2:ZMod q), a=2^j*2 := by
  let : Fact q.Prime := ⟨pr⟩
  have two : (2:ZMod q)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  let g := (isUnit_iff_ne_zero.mpr two).unit
  let u := (isUnit_iff_ne_zero.mpr nz).unit
  have ord : orderOf g=orderOf (2:ZMod q) := by rw [←orderOf_units];rfl
  have top : Subgroup.zpowers g=⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,ord,full,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      Nat.totient_prime pr]
  have mem : u/g∈Subgroup.zpowers g := by rw [top];trivial
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp ((isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.mp mem)
  have eq' : g^j*g=u := by rw [eq];simp
  exact ⟨j,ord ▸ Finset.mem_range.mp hj,by simpa [g,u] using (congrArg Units.val eq').symm⟩

private theorem factorial_monotone (q : ℕ) :
    Monotone (fun m : ℕ => m+m.factorial.factorization q) := by
  intro a b le
  exact Nat.add_le_add le ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero a)
    (Nat.factorial_ne_zero b)).mpr (Nat.factorial_dvd_factorial le) q)

theorem exponent_monotone (q : ℕ) : Monotone (fun k => exponent k q) := by
  intro a b le
  unfold exponent
  split
  · rfl
  · dsimp only
    split
    · exact Nat.div_le_div_right le
    · exact factorial_monotone q (Nat.div_le_div_right le)

private theorem valuation_succ_lt {q m : ℕ} (pr : q.Prime) (odd : 2<q) (mp : 0 < m) :
    (m+1).factorization q < m := by
  have growth (n : ℕ) : n+2<q^(n+1) := by
    induction n with
    | zero => simpa using odd
    | succ n ih => rw [pow_succ];nlinarith
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  by_contra! le
  have dvd := (pr.pow_dvd_iff_le_factorization (by omega : a+1+1≠0)).mpr le
  exact (Nat.not_le_of_gt (growth a)) (Nat.le_of_dvd (by omega) dvd)

theorem exponent_two_branches {q k j : ℕ} (pr : q.Prime) (odd : 2<q)
    (large : q-1≤k) (small : j<q-1) : exponent (j+k) q ≤ 2*exponent k q := by
  let d := q-1
  have dp : 0<d := by dsimp [d];omega
  have mp : 0<k/d := (Nat.div_pos (by simpa [d] using large) dp)
  have count : (j+k)/d≤k/d+1 := by
    rw [←Nat.add_div_right _ dp]
    exact Nat.div_le_div_right (by dsimp [d];omega)
  unfold exponent
  split
  · simp
  · dsimp only
    split
    · change (j+k)/d ≤ 2*(k/d)
      omega
    · have upper := factorial_monotone q count
      have v := valuation_succ_lt pr odd mp
      change _ ≤ 2*(k/d+(k/d).factorial.factorization q)
      apply le_trans upper
      dsimp only
      rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply]
      omega

#print axioms primitive_phase
#print axioms exponent_two_branches
end CunninghamChain.ShiftedDivisor
