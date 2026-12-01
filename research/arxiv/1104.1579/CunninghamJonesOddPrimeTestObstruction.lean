import CunninghamJonesUniversalQuadraticTest

/-! Simultaneous obstruction to excluding quadratic factors by odd-prime reductions. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial Finset

theorem arbitrarily_late_unit_shift {M : ℕ} (odd : Odd M) (bound : ℕ) :
    ∃ t : ℕ, bound<t ∧ Odd t ∧ jonesConstant t ≡ 1 [MOD M] := by
  let f := (3*M).totient
  have fp : 0<f := Nat.totient_pos.mpr (Nat.mul_pos (by decide) odd.pos)
  let k := f*(bound+2)
  have large : bound+2≤k := by dsimp [k];nlinarith
  let t := 2*k-1
  have oddt : Odd t := ⟨k-1,by dsimp [t];omega⟩
  refine ⟨t,by dsimp [t];omega,oddt,?_⟩
  have co : Nat.Coprime 2 (3*M) := ((by decide : Odd 3).mul odd).coprime_two_left
  have e := (Nat.ModEq.pow_totient co).pow (2*(bound+2))
  have exp : t+1=f*(2*(bound+2)) := by
    have et : t+1=2*k := by dsimp [t];omega
    rw [et];dsimp [k];ring
  have two : 2^(t+1) ≡ 1 [MOD 3*M] := by simpa only [exp,pow_mul,one_pow,f] using e
  have prod : 3*jonesConstant t=2^(t+1)+2 := by rw [parameter_relation oddt,pow_succ];ring
  apply Nat.ModEq.mul_left_cancel' (c:=3) (by decide)
  simpa only [prod,Nat.reduceAdd, Nat.mul_one] using two.add_right 2

theorem common_quadratic_reduction {M j : ℕ} (odd : Odd M) (step : 3∣j+1) (bound : ℕ) :
    ∃ t : ℕ,bound<t ∧ Odd t ∧ ∀ p : ℕ,p∣M →
      cyclotomic 3 (ZMod p)∣(jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨t,high,ot,res⟩ := arbitrarily_late_unit_shift odd bound
  refine ⟨t,high,ot,?_⟩
  intro p dp
  have one : (jonesConstant t:ZMod p)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 p).mpr (res.of_dvd dp)
  have iden : (jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom (ZMod p))=
      ∑ i ∈ range (j+1),(X:(ZMod p)[X])^i := by
    simp only [jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast,one,C_1]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [iden]
  exact cyclotomic_dvd_geom_sum_of_dvd _ step (by decide)

#print axioms common_quadratic_reduction
end CunninghamChain.JonesDegreeTests
