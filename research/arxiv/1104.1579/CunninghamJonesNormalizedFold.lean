import CunninghamJonesCompressedMarkBudget

/-! Normalize the principal step by its gcd with the successor. All
quotient budgets then depend on one reduced center and one orbit period. -/

namespace CunninghamChain.CyclicJones

namespace SmoothFold

def width (N : ℕ) : ℕ := Nat.gcd 960 N
def period (N : ℕ) : ℕ := N / width N
def orbitSize (D : ℕ) (C z : ℤ) := D / D.gcd (z-C).natAbs
def weight (D s : ℕ) (C z : ℤ) := if s∣orbitSize D C z then s^2 else 0

theorem width_pos (N : ℕ) : 0<width N := Nat.gcd_pos_of_pos_left _ (by decide)
theorem factor_period (N : ℕ) : width N*period N=N :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
theorem period_pos {N : ℕ} (hn : 0<N) : 0<period N := by
  unfold period
  exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right ..)) (width_pos N)

theorem compressed_gcd (N : ℕ) (u : ℤ) :
    Int.gcd (960*u) (N:ℤ) = width N*(period N).gcd u.natAbs := by
  let k := 960/width N
  have base : width N*k=960 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have cop : k.Coprime (period N) := Nat.coprime_div_gcd_div_gcd (width_pos N)
  change (960*u).natAbs.gcd (N:ℤ).natAbs=_
  simp only [Int.natAbs_mul,Int.natAbs_natCast,show (960:ℤ).natAbs=960 by decide]
  calc
    (960*u.natAbs).gcd N = (width N*period N).gcd (width N*(k*u.natAbs)) := by
      rw [←Nat.mul_assoc,base,factor_period,Nat.gcd_comm]
    _ = _ := by rw [Nat.gcd_mul_left,cop.gcd_mul_left_cancel_right]

theorem weight_eq {N s : ℕ} (sd : s∣period N) (C z : ℤ) :
    foldWeight N (N/s) s C z=weight (period N) s C z := by
  have div : s∣N := sd.trans ⟨width N,by rw [mul_comm,factor_period]⟩
  have gdiv := Nat.gcd_dvd_left (period N) (z-C).natAbs
  have iff : width N*(period N).gcd (z-C).natAbs ∣ N/s ↔ s∣orbitSize (period N) C z := by
    rw [Nat.dvd_div_iff_mul_dvd div,orbitSize,Nat.dvd_div_iff_mul_dvd gdiv]
    conv_lhs => rhs; rw [←factor_period N]
    rw [show s*(width N*(period N).gcd (z-C).natAbs)=
        width N*((period N).gcd (z-C).natAbs*s) by ring]
    exact Nat.mul_dvd_mul_iff_left (width_pos N)
  simp only [foldWeight,weight,compressed_gcd,iff]

theorem reduce_center {N : ℕ} [NeZero N] (H : Cyc ℤ N) (C : ZMod N)
    (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x) :
    ∃ c : Fin (period N), ∀ x u : ZMod N,H.coeff (x+960*u*(x-(c.val:ZMod N)))=H.coeff x := by
  let D := period N
  have pos := period_pos (Nat.pos_of_ne_zero (NeZero.ne N))
  let c : Fin D := ⟨C.val%D,Nat.mod_lt _ pos⟩
  have div : N∣960*D := by
    let k := 960/width N
    have hw : width N*k=960 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    refine ⟨k,?_⟩
    calc
      960*D = (width N*k)*D := by rw [hw]
      _ = (width N*period N)*k := by dsimp [D];ring
      _ = N*k := by rw [factor_period]
  have zero : (960:ZMod N)*(D:ZMod N)=0 := by
    have q := (ZMod.natCast_eq_zero_iff (960*D) N).mpr div
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using q
  have split : (c.val:ZMod N)+(D:ZMod N)*((C.val/D:ℕ):ZMod N)=C := by
    have e := congrArg (fun n : ℕ => (n:ZMod N)) (Nat.mod_add_div C.val D)
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,c] using e
  refine ⟨c,?_⟩
  intro x u
  have addr : x+960*u*(x-(c.val:ZMod N))=x+960*u*(x-C) := by
    linear_combination -960*u*split + u*((C.val/D:ℕ):ZMod N)*zero
  rw [addr,inv]

#print axioms compressed_gcd
#print axioms weight_eq
#print axioms reduce_center
end SmoothFold
end CunninghamChain.CyclicJones
