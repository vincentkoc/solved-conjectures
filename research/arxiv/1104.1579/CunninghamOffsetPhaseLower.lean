import CunninghamOffsetPhaseTransfer

/-! Lift a prescribed phase to the modulus needed by the local exponent. -/
namespace CunninghamChain.ShiftedDivisor
open PairedFixedDivisor

theorem positive_rep {m : ℕ} (mp : 0 < m) (a : ZMod m) :
    ∃ x : ℕ, 0<x ∧ (x:ZMod m)=a := by
  let : NeZero m := ⟨mp.ne'⟩
  exact ⟨a.val+m,by omega,by simp⟩

theorem reduce_coordinate {m n : ℕ} (d : m∣n) (b : Bool) (x : ℕ) :
    ZMod.castHom d (ZMod m) (coordinate (m:=n) b x)=coordinate b x := by
  cases b <;> simp only [coordinate,Bool.false_eq_true,if_false,if_true,map_add,map_one,map_natCast,map_sub]

theorem lift_phase {q e j x : ℕ} (pr : q.Prime) (odd : 2<q) (ep : 0<e) (b : Bool)
    (phase : coordinate (m:=q) b x=2^j*2) :
    ∃ y : ℕ, 0<y ∧ (y:ZMod q)=1 ∧ coordinate (m:=q^e) b x=2^j*coordinate true y := by
  have two : IsUnit (2:ZMod (q^e)) := by
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) pr ep).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  obtain ⟨z,hz⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (two.pow j)).2 (coordinate b x)
  obtain ⟨y,yp,hy⟩ := positive_rep (pow_pos pr.pos e) (z-1)
  have eq : coordinate (m:=q^e) b x=2^j*coordinate true y := by
    simpa [coordinate,hy] using hz.symm
  refine ⟨y,yp,?_,eq⟩
  let red := ZMod.castHom (dvd_pow_self q ep.ne') (ZMod q)
  have copy := congrArg red eq
  have reduced : coordinate (m:=q) b x=2^j*coordinate true y := by
    simpa only [red,map_mul,map_pow,map_ofNat,reduce_coordinate] using copy
  have u : IsUnit (2:ZMod q) := by simpa only [red,map_ofNat] using two.map red
  have e' := (u.pow j).mul_right_inj.mp (reduced.symm.trans phase)
  change (y:ZMod q)+1=2 at e'
  linear_combination e'

theorem phase_lower_bound {q j k x : ℕ} (pr : q.Prime) (odd : 2<q) (xp : 0<x)
    (small : j<orderOf (2:ZMod q)) (b : Bool) (phase : coordinate (m:=q) b x=2^j*2) :
    exponent (j+k) q ≤ (branch b k x).factorization q := by
  let e := exponent (j+k) q
  change e ≤ _
  by_cases ep : 0<e
  · obtain ⟨y,yp,one,eq⟩ := lift_phase (e:=e) pr odd ep b phase
    obtain ⟨_,_,_,_,lower⟩ := local_minimum (j+k) pr
    apply (pr.pow_dvd_iff_le_factorization (branch_pos b k xp).ne').mp
    apply (phase_transfer pr ep xp yp one small b eq).mpr
    exact (pr.pow_dvd_iff_le_factorization (prefix_pos _ yp).ne').mpr (lower y yp)
  · omega

#print axioms lift_phase
#print axioms phase_lower_bound
end CunninghamChain.ShiftedDivisor
