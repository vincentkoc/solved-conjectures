import Green51FrobeniusOrbitPairBudget

/-! # Comparison of the orbit error with its density at large binary field degree -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51FrobeniusCubicOrbit Green51SparseOrbitCounts
open Green51RandomFrobeniusShears
open scoped Classical Topology

namespace Green51RepairCapacity

theorem orbit_density_comparison {q h g : ℝ} (qtop : 2≤q) (hp : 0<h) (gp : 0≤g)
    (prod : h*g=q-1) (scale : 4*g^2≤Real.sqrt q) : Real.sqrt q/h≤h/q := by
  have qp : 0<q := by linarith
  have root := Real.sqrt_pos.mpr qp
  have qle : q≤2*h*g := by linarith
  have sq : q^2≤(2*h*g)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr qle) (show 0≤2*h*g+q by positivity)]
  have s := mul_le_mul_of_nonneg_left scale (sq_nonneg h)
  apply (div_le_div_iff₀ hp qp).mpr
  apply le_of_mul_le_mul_left (a:=Real.sqrt q) _ root
  nlinarith [Real.sq_sqrt qp.le,congrArg (fun u : ℝ => u*q) (Real.sq_sqrt qp.le)]

theorem orbit_error_dominated {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    {m : ℕ} (big : 256 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ) :
    let j := 2^(e+m)-3
    orbitError K j≤2*((orbit K j).card:ℝ)/Fintype.card K := by
  let j := 2^(e+m)-3
  have add : e+m-2+2=e+m := by omega
  have dj : degree (e+m-2)=j := by simp [j,degree,add]
  have pj : 0<j := by rw [←dj];exact degree_pos _
  let q : ℝ := Fintype.card K
  let h : ℝ := (orbit K j).card
  let g : ℝ := j.gcd (Fintype.card K-1)
  have qt : 2≤q := by dsimp only [q];exact_mod_cast (show 2≤Fintype.card K from Fintype.one_lt_card)
  have hp : 0<h := by dsimp only [h];exact_mod_cast card_pos.mpr (orbit_nonempty (K:=K) j)
  have prod : h*g=q-1 := by
    dsimp only [h,g,q]
    calc _ = ((Fintype.card K-1:ℕ):ℝ) := by exact_mod_cast orbit_card (K:=K) pj
         _ = _ := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),Nat.cast_one]
  have idx : j.gcd (2^m-1) ≤ 2^(3*Nat.sqrt m) := by
    calc _ ≤ 6^Nat.sqrt m := by rw [Nat.gcd_comm];exact exponent_gcd m (e+m) (by omega) (by omega)
         _ ≤ 8^Nat.sqrt m := Nat.pow_le_pow_left (by decide) _
         _ = _ := (pow_mul 2 3 _).symm
  have cast : g≤(2:ℝ)^(3*Nat.sqrt m) := by dsimp only [g];rw [dim];exact_mod_cast idx
  have rt : 16≤Nat.sqrt m := (Nat.le_sqrt).mpr big
  have room : 2*(2+6*Nat.sqrt m) ≤ m := by nlinarith [Nat.sqrt_le m,Nat.mul_le_mul_right (Nat.sqrt m) rt]
  have power : (2:ℝ)^(2+6*Nat.sqrt m) ≤ Real.sqrt q := by
    apply (Real.le_sqrt (by positivity) (by linarith : 0≤q)).mpr
    rw [←pow_mul, Nat.mul_comm]
    dsimp only [q];rw [dim,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) room
  have gp : 0≤g := by dsimp only [g];positivity
  have bound : 4*g^2≤Real.sqrt q := by
    apply le_trans _ power
    rw [pow_add,show 6*Nat.sqrt m=(3*Nat.sqrt m)*2 by omega,pow_mul]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr cast) (show 0≤(2:ℝ)^(3*Nat.sqrt m)+g by positivity)]
  have s := orbit_density_comparison qt hp gp prod bound
  change h/q+Real.sqrt q/h≤2*h/q
  linarith [mul_div_assoc 2 h q]

end Green51RepairCapacity

#print axioms Green51RepairCapacity.orbit_density_comparison
#print axioms Green51RepairCapacity.orbit_error_dominated
