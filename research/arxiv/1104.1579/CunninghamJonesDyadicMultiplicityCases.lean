import CunninghamJonesFiniteResidueScales

/-! Identify the exceptional residue at one and its radius in every repeated Jones block. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem repeated_weight_alternatives {a h d : ℕ} (odd : Odd d) {g : Binary}
    {e : ℕ} (weight : e=binaryWeight g ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod))
    (more : 1<e) :
    (g=X-1 ∧ e+1=2^h ∧ 2≤h) ∨
    (g≠X-1 ∧ g∈normalizedFactors (X^d-1:Binary) ∧ e=2^h) := by
  have w := finite_binary_weights a h d odd g
  rw [←weight] at w
  have live : g∈normalizedFactors (X^d-1:Binary) := by
    by_contra absent
    rw [if_neg absent,mul_zero,add_zero] at w
    split_ifs at w <;> omega
  have nx : g≠X := by
    rintro rfl
    have yn : (X^d-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
    obtain ⟨_,_,T,eq⟩ := (Polynomial.mem_normalizedFactors_iff yn).mp live
    have ev := congrArg (Polynomial.eval (0:ZMod 2)) eq
    simp [zero_pow odd.pos.ne'] at ev
  rw [if_pos live,if_neg nx,mul_one,zero_add] at w
  by_cases one : g=X-1
  · rw [if_pos one] at w
    refine Or.inl ⟨one,w,?_⟩
    by_contra! low
    interval_cases h <;> norm_num at w <;> omega
  · exact Or.inr ⟨one,live,by simpa only [if_neg one,add_zero] using w⟩

theorem unity_residue_scale {a h d e : ℕ} (hh : 2≤h) (more : 1<e) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    (gq : (X-1:Binary)∣blockReduction q) (deg : q.natDegree=e) {z : Dyadic}
    (hz : z∈(q.map (algebraMap ℚ_[2] Dyadic)).roots) (zp : ‖z‖≤1)
    (detect : ∀ W : ℤ[X], ‖atRoot z W‖<1 ↔ (X-1:Binary)∣W.map (reduction 1))
    (pos : 0<d) : ‖atRoot z (residueLift (X-1))‖^e=(2:ℝ)⁻¹ := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  have four : 2^h*d=4*(2^k*d) := by rw [hk,pow_add];ring
  have val := finite_linear_class_norm (Nat.mul_pos (by positivity) pos) hq (1:ℤ)
    (by simpa using gq) hz
  simp only [Int.cast_one,deg] at val
  rw [four,fourfold_specialization] at val
  apply simple_residual_lift_radius (A:=X-1) zp more detect (V:=1)
  · simp
  · intro div
    exact (by simpa using (irreducible_X_sub_C (1:ZMod 2)).not_isUnit : ¬IsUnit (X-1:Binary)) (isUnit_of_dvd_one div)
  · simpa [atRoot] using val

#print axioms repeated_weight_alternatives
#print axioms unity_residue_scale
end
end CunninghamChain.JonesFactorCounting
