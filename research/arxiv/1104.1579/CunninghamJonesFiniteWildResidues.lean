import CunninghamJonesBinaryRootLifting
import CunninghamJonesWildRootRadius

/-! The finite Jones polynomials with constant two modulo four have the same wild residue obstruction. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

def finiteModel (m j : ℕ) : DyadicPolynomial := (jonesSumPolynomial m j).map (Int.castRingHom ℤ_[2])

theorem finite_identity (m j : ℕ) :
    (X-1)*finiteModel m j=X*(X^j-1)+C (m:ℤ_[2])*(X-1) := by
  rw [finiteModel,jones_geometric_map]
  simp only [map_natCast,pow_succ]
  ring

theorem finite_binary (a j : ℕ) :
    (X-1)*(finiteModel (4*a+2) j).map PadicInt.toZMod=(X*(X^j-1):Binary) := by
  have eq := congrArg (Polynomial.map PadicInt.toZMod) (finite_identity (4*a+2) j)
  have zero : ((4*a+2:ℕ):ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
  have cz : ((4*a+2:ℕ):Binary)=0 := by simpa only [C_eq_natCast,map_zero] using congrArg (C : ZMod 2 →+* Binary) zero
  simpa only [Polynomial.map_mul,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one,
    Polynomial.map_pow,Polynomial.map_add,C_eq_natCast,Polynomial.map_natCast,cz,zero_mul,add_zero] using eq

theorem finite_second_order {n a : ℕ} {g : Binary} {A B : DyadicPolynomial}
    (nz : g≠0) (left : g∣A.map PadicInt.toZMod) (right : g∣B.map PadicInt.toZMod)
    (sub : A*B∣finiteModel (4*a+2) (2*n)) (root : g∣X^n-1) : g∣X-1 := by
  obtain ⟨G,red⟩ := Polynomial.map_surjective (f:=PadicInt.toZMod) (ZMod.ringHom_surjective _) g
  subst g
  let Z : DyadicPolynomial := X^n-1
  have dz : G.map PadicInt.toZMod∣Z.map PadicInt.toZMod := by simpa [Z] using root
  obtain ⟨u,v,h⟩ := lift_shared_binary dz
  have linear : SecondOrderAt G (2*Z) := ⟨0,u,v,by rw [h];ring⟩
  have quad := second_order_add (second_order_product dz dz (dvd_refl (Z*Z))) linear
  have orig := second_order_mul (second_order_product left right sub) (X-1)
  have tail : SecondOrderAt G (-4*C (a:ℤ_[2])*(X-1)) := ⟨0,0,-C (a:ℤ_[2])*(X-1),by ring⟩
  have total := second_order_add (second_order_add orig (second_order_mul quad (-X))) tail
  have res : SecondOrderAt G (2*(X-1)) := by
    convert total using 1
    rw [finite_identity,show 2*n=n+n by omega,pow_add]
    dsimp [Z]
    push_cast
    simp only [map_add,map_mul,map_ofNat]
    ring
  simpa using second_order_double nz res

theorem finite_root_radius {m d h : ℕ} (dp : 0<d) {z : Dyadic}
    (root : ((jonesSumPolynomial m (2^h*d)).map (Int.castRingHom Dyadic)).IsRoot z)
    (hm : ‖(m:Dyadic)‖=‖(2:Dyadic)‖) (near : ‖z^d-1‖<1) (away : ‖z-1‖=1) :
    ‖z^d-1‖^(2^h)=(2:ℝ)⁻¹ := by
  have p := congrArg (Polynomial.eval z) (jones_geometric_map (Int.castRingHom Dyadic) m (2^h*d))
  change Polynomial.eval z _=0 at root
  simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_one,eval_natCast,map_natCast,root,mul_zero] at p
  have one : ‖z^d‖=1 := by
    have lt : ‖z^d-1‖<‖(1:Dyadic)‖ := by simpa using near
    rw [show z^d=(z^d-1)+1 by ring,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne,
      max_eq_right lt.le,norm_one]
  have unit : ‖z‖=1 := by
    rw [norm_pow] at one
    apply le_antisymm
    · by_contra! gt;exact (one_lt_pow₀ gt dp.ne').ne' one
    · by_contra! lt;exact (pow_lt_one₀ (norm_nonneg z) lt dp.ne').ne one
  rw [pow_succ] at p
  have eq : z*(z^(2^h*d)-1)= -((m:Dyadic)*(z-1)) := by linear_combination -p
  have val := congrArg norm eq
  simp only [norm_mul,norm_neg,unit,away,one_mul,mul_one,hm] at val
  have hpow : (z^d)^(2^h)=z^(2^h*d) := by rw [←pow_mul,Nat.mul_comm]
  have two : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
  exact (wild_binomial_radius (by rw [two];norm_num) near h (hpow ▸ val)).trans two

#print axioms finite_second_order
#print axioms finite_root_radius
end
end CunninghamChain.JonesFactorCounting
