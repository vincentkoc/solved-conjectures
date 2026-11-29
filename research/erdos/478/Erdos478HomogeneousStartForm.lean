import Erdos478SpacingCertificate

/-! # Numerators of the factorial collision polynomial at rational arguments -/
namespace Erdos478.RationalStarts
open Finset Polynomial LocalSpacing PrimeSpacing
noncomputable section

/-- The homogeneous gap form, with the lower of the two factorial indices as variable. -/
def form {R : Type*} [CommRing R] (k : ℕ) (a b : R) : R :=
  (∏ j ∈ range k, (a+b*((k-j:ℕ):R)))-b^k

theorem form_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (a b : R) :
    f (form k a b)=form k (f a) (f b) := by
  simp [form,map_prod]

theorem form_scaled {R : Type*} [CommRing R] (k : ℕ) (b x : R) :
    form k (b*x) b=b^k*(translatedGap R k k).eval x := by
  rw [form,translatedGap,taylor_eval,eval_sub,eval_one,descPochhammer_eval_eq_prod_range,mul_sub,mul_one]
  congr 1
  calc
    _ = ∏ j ∈ range k, b*(x+(k:R)-j) := by
      apply prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (mem_range.mp hj).le]
      ring
    _ = _ := by rw [prod_mul_distrib];simp

theorem form_ne_zero {k : ℕ} (hk : 2≤k) (a : ℤ) {b : ℕ} (hb : 0<b) :
    form k a (b:ℤ)≠0 := by
  intro hz
  let x := (a:ℚ)/b
  have nz : (b:ℚ)≠0 := (Nat.cast_pos.mpr hb).ne'
  have ax : (a:ℚ)=(b:ℚ)*x := by dsimp [x];field_simp
  have h := congrArg (Int.castRingHom ℚ) hz
  rw [form_map] at h
  change form k (a:ℚ) ((b:ℤ):ℚ)=0 at h
  push_cast at h
  rw [ax,form_scaled] at h
  have root : (translatedGap ℚ k k).IsRoot x := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ nz)
  apply (translated_irreducible k (by omega : 0<k)).not_isRoot_of_natDegree_ne_one _ root
  rw [(translated_degree ℚ k (by omega : 0<k)).natDegree_eq]
  omega

theorem collision_form_zero {p i k : ℕ} (hp : p.Prime) (hit : Collision p i k)
    (a : ℤ) (b : ℕ) (lift : (a:ZMod p)=(b:ZMod p)*i) :
    ((form k a (b:ℤ):ℤ):ZMod p)=0 := by
  have hk := hit.2.1
  have root := collision_root (a:=i) hp (le_refl i) (by omega : i < i+k) hit.2.2.1 hit.2.2.2
  simp only [Nat.add_sub_cancel_left,IsRoot.def] at root
  have eq := form_map (Int.castRingHom (ZMod p)) k a (b:ℤ)
  change ((form k a (b:ℤ):ℤ):ZMod p)=form k (a:ZMod p) ((b:ℤ):ZMod p) at eq
  rw [eq,Int.cast_natCast,lift,form_scaled,root,mul_zero]

#print axioms form
#print axioms form_map
#print axioms form_scaled
#print axioms form_ne_zero
#print axioms collision_form_zero
end
end Erdos478.RationalStarts
