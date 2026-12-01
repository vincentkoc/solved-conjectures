import CunninghamJonesCyclicMultiplierLift

/-! A full-order principal residue accounts for every lift of one. -/
namespace CunninghamChain.CyclicJones

theorem principal_coverage {m L b c : ℕ} (hm : 1 < m) (hL : 0 < L)
    (hb : b ≡ 1 [MOD m]) (hc : c ≡ 1 [MOD m])
    (ord : L ≤ orderOf (b : ZMod (m*L))) :
    ∃ k : ℕ, (b : ZMod (m*L))^k=c := by
  let : NeZero (m*L) := ⟨Nat.mul_ne_zero (by omega) hL.ne'⟩
  let code (v : ZMod (m*L)) : Fin L := ⟨v.val/m,
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using ZMod.val_lt v)⟩
  have rem (v : ℕ) (hv : v ≡ 1 [MOD m]) : (v:ZMod (m*L)).val % m=1 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (dvd_mul_right m L)]
    exact (show v%m=1%m from hv).trans (Nat.mod_eq_of_lt hm)
  have injcode {v w : ZMod (m*L)} (hv : v.val%m=1) (hw : w.val%m=1)
      (h : code v=code w) : v=w := by
    have e : v.val/m=w.val/m := congrArg Fin.val h
    have l := Nat.mod_add_div v.val m
    have r := Nat.mod_add_div w.val m
    rw [hv,e] at l
    rw [hw] at r
    exact ZMod.val_injective _ (l.symm.trans r)
  let f (k : Fin L) := code ((b:ZMod (m*L))^k.val)
  have residue (k : ℕ) : ((b:ZMod (m*L))^k).val%m=1 := by
    rw [←Nat.cast_pow]
    exact rem _ (by simpa using hb.pow k)
  have inj : Function.Injective f := by
    intro k l eq
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (k.isLt.trans_le ord) (l.isLt.trans_le ord)
      (injcode (residue _) (residue _) eq)
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj (code (c:ZMod (m*L)))
  exact ⟨k.val,injcode (residue _) (rem c hc) hk⟩

theorem order_from_returns {m L b : ℕ} (cop : b.Coprime (m*L)) (nz : m*L≠0)
    (h : ∀ n : ℕ, 0 < n → (b:ZMod (m*L))^n=1 → L∣n) :
    L ≤ orderOf (b : ZMod (m*L)) := by
  let : NeZero (m*L) := ⟨nz⟩
  have per : IsOfFinOrder (b:ZMod (m*L)) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨(m*L).totient,Nat.totient_pos.mpr (by omega),by
      simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient cop)⟩
  exact Nat.le_of_dvd per.orderOf_pos (h _ per.orderOf_pos (pow_orderOf_eq_one _))

#print axioms principal_coverage
end CunninghamChain.CyclicJones
