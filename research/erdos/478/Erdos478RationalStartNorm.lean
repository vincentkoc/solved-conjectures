import Erdos478HomogeneousStartForm

/-! # Size and divisibility of a lifted factorial collision -/
namespace Erdos478.RationalStarts
open Finset PrimeSpacing
noncomputable section

def norm (k : ℕ) (a : ℤ) (b : ℕ) := (form k a (b:ℤ)).natAbs

theorem norm_pos {k : ℕ} (hk : 2≤k) (a : ℤ) {b : ℕ} (hb : 0<b) : 0<norm k a b :=
  Int.natAbs_pos.mpr (form_ne_zero hk a hb)

theorem prime_dvd_norm {p i k : ℕ} (hp : p.Prime) (h : Collision p i k)
    (a : ℤ) (b : ℕ) (lift : (a:ZMod p)=(b:ZMod p)*i) : p∣norm k a b := by
  have z := collision_form_zero hp h a b lift
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)

theorem norm_le (k : ℕ) (a : ℤ) (b : ℕ) (hk : 0<k) :
    norm k a b ≤ 2*(a.natAbs+b*k)^k := by
  let v (j : ℕ) : ℤ := a+(b:ℤ)*((k-j:ℕ):ℤ)
  have single (j : ℕ) : (v j).natAbs≤a.natAbs+b*k := by
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.sub_le _ _)) _
  have prod_bound : (∏ j ∈ range k, v j).natAbs≤(a.natAbs+b*k)^k := by
    calc
      _=∏ j ∈ range k, (v j).natAbs := map_prod Int.natAbsHom v _
      _≤∏ _j ∈ range k,(a.natAbs+b*k) := prod_le_prod' (fun j _ => single j)
      _=_ := by simp
  have bb : b≤a.natAbs+b*k := by have := Nat.le_mul_of_pos_right b hk;omega
  change (_-(_ : ℤ)^k).natAbs≤_
  have le := Int.natAbs_sub_le (∏ j ∈ range k,v j) ((b:ℤ)^k)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at le
  exact le.trans (by have := Nat.pow_le_pow_left bb k;omega)

theorem quadratic_norm (a : ℤ) (b : ℕ) : form 2 a (b:ℤ)=a*a+3*a*b+b*b := by
  norm_num [form,prod_range_succ]
  ring

/-- The square-root obstruction at gap two holds at every prime. -/
theorem quadratic_height {p i : ℕ} (hp : p.Prime) (h : Collision p i 2) (a : ℤ) {b : ℕ} (hb : 0<b)
    (lift : (a:ZMod p)=(b:ZMod p)*i) : p≤5*(max a.natAbs b)^2 := by
  let H := max a.natAbs b
  have av : a.natAbs≤H := le_max_left _ _
  have bv : b≤H := le_max_right _ _
  have bound (u v : ℕ) (hu : u≤H) (hv : v≤H) := Nat.mul_le_mul hu hv
  apply (Nat.le_of_dvd (norm_pos (by decide : 2≤2) a hb) (prime_dvd_norm hp h a b lift)).trans
  rw [norm,quadratic_norm]
  have z := Int.natAbs_add_le (a*a+3*a*b) ((b:ℤ)*b)
  have y := Int.natAbs_add_le (a*a) (3*a*b)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at z y
  change (a*a+3*a*b+(b:ℤ)*b).natAbs≤5*H^2
  norm_num at y
  nlinarith [bound _ _ av av,bound _ _ av bv,bound _ _ bv bv]

#print axioms norm
#print axioms norm_pos
#print axioms prime_dvd_norm
#print axioms norm_le
#print axioms quadratic_norm
#print axioms quadratic_height
end
end Erdos478.RationalStarts
