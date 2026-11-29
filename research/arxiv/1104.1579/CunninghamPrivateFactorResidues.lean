import CunninghamPrivateFactorSites

/-! Unit residue classes which select prime divisors unique to a given
positive site among both Cunningham recurrences. -/
namespace CunninghamChain.PrivateFactors
open Finset
open scoped Classical
noncomputable section

def site (b : Bool) (p j : ℕ) := if b then firstKindTerm p j else secondKindTerm p j

def privatePrimes (p H : ℕ) (b : Bool) (i : ℕ) : Finset ℕ :=
  (site b p i).primeFactors.filter fun q => ¬q∣p ∧ ∀ c : Bool, ∀ j∈Icc 1 H,
    (b=c → i≠j) → ¬q∣site c p j

def residue (b : Bool) (i q : ℕ) : ZMod q :=
  -((intercept b ((2:ℤ)^i):ℤ):ZMod q) * ((2:ZMod q)^i)⁻¹

private theorem slope_ne {q H i : ℕ} (ip : 0 < i) (ih : i≤H) (large : 2*(2^H)^2 < q) :
    (2:ZMod q)^i≠0 ∧ (2:ZMod q)^i≠1 := by
  have pos : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) ip.ne'
  have step : 2^i ≤ 2^H := Nat.pow_le_pow_right (by decide) ih
  have maxpos : 0 < (2:ℕ)^H := by positivity
  have low : 2^i<q := by nlinarith [sq_nonneg ((2:ℤ)^H-1),Nat.le_mul_self (2^H)]
  have e : ((2^i:ℕ):ZMod q)=(2:ZMod q)^i := by norm_cast
  constructor
  · intro h
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0<2^i) low ((ZMod.natCast_eq_zero_iff (2^i) q).mp (e.trans h))
  · intro h
    have hh : (2^i:ℕ) ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using e.trans h)
    have := hh.eq_of_lt_of_lt low (by omega)
    omega

theorem residue_unit (b : Bool) {i H q : ℕ} (ip : 0 < i) (ih : i≤H) (pr : q.Prime)
    (large : 2*(2^H)^2 < q) : IsUnit (residue b i q) := by
  let _ : Fact q.Prime := ⟨pr⟩
  obtain ⟨nz,ne⟩ := slope_ne ip ih large
  rw [isUnit_iff_ne_zero]
  unfold residue
  apply mul_ne_zero _ (inv_ne_zero nz)
  cases b <;> simp [intercept,sub_ne_zero,ne,Ne.symm ne]

private theorem site_pos (b : Bool) {p : ℕ} (hp : 0<p) (j : ℕ) : 0<site b p j := by
  induction j with
  | zero => cases b <;> exact hp
  | succ j ih =>
    cases b <;> simp only [site, Bool.false_eq_true, if_false, if_true, firstKindTerm, secondKindTerm] at * <;> omega

theorem residue_mem_private (b : Bool) {i H p q : ℕ} (ip : 0 < i) (ih : i≤H)
    (pp : p.Prime) (qp : q.Prime) (large : 2*(2^H)^2 < q) (hit : (p:ZMod q)=residue b i q) :
    q∈privatePrimes p H b i := by
  let _ : Fact q.Prime := ⟨qp⟩
  obtain ⟨nz,_⟩ := slope_ne ip ih large
  have zero : (site b p i : ZMod q)=0 := by
    have eq₀ : (site b p i : ℤ)=(2:ℤ)^i*p+intercept b (2^i) := term_affine b pp.pos i
    have eq := congrArg (Int.cast : ℤ→ZMod q) eq₀
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at eq
    rw [eq,hit,residue]
    field_simp
    ring
  have dvd := (ZMod.natCast_eq_zero_iff ..).mp zero
  have pos := site_pos b pp.pos i
  unfold privatePrimes
  simp only [mem_filter]
  refine ⟨Nat.mem_primeFactors.mpr ⟨qp,dvd,pos.ne'⟩,?_,?_⟩
  · intro h
    exact (residue_unit b ip ih qp large).ne_zero (hit.symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr h))
  · intro c j hj diff
    exact private_divisor pp.pos b c (by omega) (mem_Icc.mp hj).1 ih (mem_Icc.mp hj).2 diff large dvd

#print axioms residue_unit
#print axioms residue_mem_private
end
end CunninghamChain.PrivateFactors
