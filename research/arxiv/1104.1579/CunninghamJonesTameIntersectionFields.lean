import CunninghamJonesTameCompositum
import CunninghamJonesTameConductorOrders
import CunninghamJonesIntersectionDegreeBound

/-! The intersection of two dyadic Jones fields is indexed by the gcd
of the two powers' exponents. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open IntermediateField Module
noncomputable section

abbrev jonesClosure (h : ℕ) := radicalClosure (tameConductor h)

theorem odd_lcm {a b : ℕ} (oa : Odd a) (ob : Odd b) : Odd (a.lcm b) :=
  Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr (oa.mul ob)).of_dvd_left (Nat.lcm_dvd_mul a b))

theorem jones_degree {h : ℕ} (hp : 0<h) :
    finrank ℚ_[2] (jonesClosure h)=h*tameConductor h := mersenne_splitting_degree hp

theorem joint_degree {h k : ℕ} (hp : 0<h) (kp : 0<k) :
    finrank ℚ_[2] ↥(jonesClosure h⊔jonesClosure k)=
      h.lcm k*(tameConductor h).lcm (tameConductor k) := by
  rw [radical_compositum (conductor_pos hp) (conductor_pos kp),
    binomial_splitting_degree (odd_lcm (conductor_odd hp) (conductor_odd kp)),
    order_two_lcm,order_two_mersenne hp,order_two_mersenne kp]

theorem gcd_degree_product {h k : ℕ} (hp : 0<h) (kp : 0<k) :
    finrank ℚ_[2] (jonesClosure (h.gcd k))*finrank ℚ_[2] ↥(jonesClosure h⊔jonesClosure k)=
      finrank ℚ_[2] (jonesClosure h)*finrank ℚ_[2] (jonesClosure k) := by
  rw [jones_degree (Nat.gcd_pos_of_pos_left _ hp),joint_degree hp kp,jones_degree hp,jones_degree kp,
    ←conductor_gcd]
  calc _ = (h.gcd k*h.lcm k)*((tameConductor h).gcd (tameConductor k)*(tameConductor h).lcm (tameConductor k)) := by ring
       _ = _ := by rw [Nat.gcd_mul_lcm,Nat.gcd_mul_lcm];ring

theorem jones_intersection {h k : ℕ} (hp : 0<h) (kp : 0<k) :
    jonesClosure h⊓jonesClosure k=jonesClosure (h.gcd k) := by
  have gp := Nat.gcd_pos_of_pos_left k hp
  have sub : jonesClosure (h.gcd k)≤jonesClosure h⊓jonesClosure k :=
    le_inf (closure_mono (conductor_pos hp) ((conductor_dvd gp).mpr (Nat.gcd_dvd_left ..)))
      (closure_mono (conductor_pos kp) ((conductor_dvd gp).mpr (Nat.gcd_dvd_right ..)))
  have bound := common_degree_bound (A:=jonesClosure h) (B:=jonesClosure k) inf_le_left inf_le_right
  rw [←gcd_degree_product hp kp] at bound
  have pos : 0<finrank ℚ_[2] ↥(jonesClosure h⊔jonesClosure k) := by
    rw [joint_degree hp kp]
    exact Nat.mul_pos (Nat.lcm_pos hp kp) (Nat.lcm_pos (conductor_pos hp) (conductor_pos kp))
  let : FiniteDimensional ℚ_[2] (jonesClosure h) :=
    FiniteDimensional.of_finrank_pos ((jones_degree hp).symm ▸ Nat.mul_pos hp (conductor_pos hp))
  let : FiniteDimensional ℚ_[2] ↥(jonesClosure h⊓jonesClosure k) :=
    Module.Finite.of_injective ((IntermediateField.inclusion inf_le_left).toLinearMap)
      (IntermediateField.inclusion_injective inf_le_left)
  exact (IntermediateField.eq_of_le_of_finrank_le sub (Nat.le_of_mul_le_mul_right bound pos)).symm

#print axioms joint_degree
#print axioms jones_intersection
end
end CunninghamChain.JonesFactorCounting.TameFields
