import CunninghamJonesDegreeTwentySixResidues
import CunninghamJonesUniversalQuadraticTest

/-! Twelve finite-field tests cover every odd parameter in the height range. -/
namespace CunninghamChain.JonesQuadraticTrace
open Polynomial Finset JonesDegreeTests

def tests : List (ℕ × ℕ) := [
  (7, 55),
  (13, 8131),
  (17, 124323),
  (19, 284867),
  (23, 6271563),
  (29, 67445003),
  (31, 1467698763),
  (37, 44847798375),
  (43, 5073409661551),
  (47, 137553297304695),
  (53, 4649306799934287),
  (59, 148381892931485515)]

theorem allows_constant {m p mask : ℕ} [Fact p.Prime]
    (valid : ∀ u v : ZMod p, allows p mask u v = true)
    {A : ℤ[X]} (mon : A.Monic) (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m 26) :
    mask.testBit (m%p)=true := by
  let f := Int.castRingHom (ZMod p)
  have mapped := Polynomial.map_dvd f dv
  have eq : (jonesSumPolynomial m 26).map f =
      C (m:ZMod p)+X*(∑ i ∈ range 26,(X:(ZMod p)[X])^i) := by
    simp only [f,jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
    rw [Finset.mul_sum]
    simp only [pow_succ']
  rw [eq] at mapped
  let u := -(A.map f).coeff 1
  let v := -(A.map f).coeff 0
  have h : remainderPair u v (m:ZMod p) 26=(0,0) :=
    quadratic_divisor_pair (mon.map f) ((mon.natDegree_map f).trans deg) mapped
  have h0:=congrArg Prod.fst h
  have h1:=congrArg Prod.snd h
  change (m:ZMod p)+v*(geometricPair u v 26).2=0 at h0
  change (geometricPair u v 26).1+u*(geometricPair u v 26).2=0 at h1
  have E : -v*(geometricPair u v 26).2=(m:ZMod p) := by linear_combination -h0
  simpa only [allows,h1,ne_eq,not_true_eq_false,decide_false,Bool.false_or,E,ZMod.val_natCast] using valid u v

def passes (m : ℕ) : Bool := tests.all (fun row=>row.2.testBit (m%row.1))

theorem passes_of_factor {m : ℕ} {A : ℤ[X]} (mon : A.Monic) (deg : A.natDegree=2)
    (dv : A ∣ jonesSumPolynomial m 26) : passes m=true := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have c7 := allows_constant allowed_7 mon deg dv
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have c13 := allows_constant allowed_13 mon deg dv
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have c17 := allows_constant allowed_17 mon deg dv
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have c19 := allows_constant allowed_19 mon deg dv
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have c23 := allows_constant allowed_23 mon deg dv
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have c29 := allows_constant allowed_29 mon deg dv
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have c31 := allows_constant allowed_31 mon deg dv
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have c37 := allows_constant allowed_37 mon deg dv
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  have c43 := allows_constant allowed_43 mon deg dv
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  have c47 := allows_constant allowed_47 mon deg dv
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  have c53 := allows_constant allowed_53 mon deg dv
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  have c59 := allows_constant allowed_59 mon deg dv
  simp [passes,tests,c7,c13,c17,c19,c23,c29,c31,c37,c43,c47,c53,c59]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem finite_coverage :
    (List.range 3466).all (fun k=> !passes (jonesConstant (2*k+1)))=true := by decide +kernel

theorem absent_below_bound {t : ℕ} (odd : Odd t) (small : t ≤ 6931)
    {A : ℤ[X]} (mon : A.Monic) (dv : A ∣ jonesSumPolynomial (jonesConstant t) 26) :
    A.natDegree≠2 := by
  intro two
  obtain ⟨k,rfl⟩:=odd
  have good:=List.all_eq_true.mp finite_coverage k (List.mem_range.mpr (by omega))
  simp [passes_of_factor mon two dv] at good

#print axioms absent_below_bound
end CunninghamChain.JonesQuadraticTrace
