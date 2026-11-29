import CunninghamJonesCommonOrder

/-! A splitting of Jones factor constants must separate coefficient
primes whose reductions allow complementary rational factor degrees. -/
namespace CunninghamChain
open Polynomial
open scoped Polynomial

def JonesOrderLink (j p s : ℕ) : Prop :=
  ¬p∣j ∧ ¬s∣j ∧ ∃ k : ℕ, ¬k∣j ∧
    ∀ q : ℕ,q.Prime → q∣j → k∣orderOf (p:ZMod q) ∧ k∣orderOf (s:ZMod q)

private theorem coeff_one_jones {m j : ℕ} (hj : 0<j) : (jonesSumPolynomial m j).coeff 1=1 := by
  simp [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,hj]

theorem jones_factor_constants_coprime {m j : ℕ} (hj : 0<j)
    {A B : ℤ[X]} (hab : A*B=jonesSumPolynomial m j) : (A.coeff 0).natAbs.Coprime (B.coeff 0).natAbs := by
  by_contra no
  obtain ⟨p,pr,ap,bp⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have dv {z : ℤ} (h : p∣z.natAbs) : (p:ℤ)∣z := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
  have left := dvd_mul_of_dvd_left (dv ap) (B.coeff 1)
  have right := dvd_mul_of_dvd_right (dv bp) (A.coeff 1)
  have one := dvd_add left right
  rw [←mul_coeff_one,hab,coeff_one_jones hj] at one
  exact pr.not_dvd_one (by exact_mod_cast one)

theorem jones_factor_constants_product {m j : ℕ} {A B : ℤ[X]} (hab : A*B=jonesSumPolynomial m j) :
    (A.coeff 0).natAbs*(B.coeff 0).natAbs=m := by
  have eq : A.coeff 0*B.coeff 0=(m:ℤ) := by
    simpa [mul_coeff_zero,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow] using
      congrArg (fun D : ℤ[X] => D.coeff 0) hab
  simpa [Int.natAbs_mul] using congrArg Int.natAbs eq

/-- An edge of the order graph cannot join prime divisors of opposite factor constants. -/
theorem jones_no_link_across_factors {p s m j : ℕ} (hj : 0<j) {A B : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic) (hab : A*B=jonesSumPolynomial m j)
    (pp : p.Prime) (sp : s.Prime) (pu : p∣(A.coeff 0).natAbs) (sv : s∣(B.coeff 0).natAbs) :
    ¬JonesOrderLink j p s := by
  rintro ⟨pj,sj,k,kj,ord⟩
  have prod := jones_factor_constants_product hab
  let : Fact p.Prime := ⟨pp⟩
  let : Fact s.Prime := ⟨sp⟩
  have degA := jones_complementary_factor_degree hj (prod ▸ dvd_mul_of_dvd_right sv _) sj
    (fun q qp qj => (ord q qp qj).2) ha hab ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr sv)))
  have degB := jones_complementary_factor_degree hj (prod ▸ dvd_mul_of_dvd_left pu _) pj
    (fun q qp qj => (ord q qp qj).1) hb ((mul_comm ..).trans hab) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr pu)))
  have deg : A.natDegree+B.natDegree=j := by simpa only [ha.natDegree_mul hb,(jonesSumPolynomial_shape m j).1] using congrArg natDegree hab
  exact kj (deg ▸ dvd_add degA degB)

theorem jones_irreducible_of_order_cuts {m j : ℕ} (hm : 2 ≤ m) (hj : 0<j)
    (cross : ∀ u v : ℕ,1<u → 1<v → u*v=m → u.Coprime v →
      ∃ p s : ℕ,p.Prime ∧ p∣u ∧ s.Prime ∧ s∣v ∧ JonesOrderLink j p s) :
    Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) := by
  obtain ⟨hN,hmon⟩ := jonesSumPolynomial_shape m j
  have mon := hmon hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun e => by rw [e,natDegree_one] at hN;omega,?_⟩
  intro A B ha hb hab
  by_contra! nonconst
  let u := (A.coeff 0).natAbs
  let v := (B.coeff 0).natAbs
  have ua := jones_factor_constant_gt_one hm ha (hab ▸ dvd_mul_right ..) (Nat.pos_of_ne_zero nonconst.1)
  have vb := jones_factor_constant_gt_one hm hb (hab ▸ dvd_mul_left ..) (Nat.pos_of_ne_zero nonconst.2)
  obtain ⟨p,s,pp,pu,sp,sv,link⟩ := cross u v ua vb (jones_factor_constants_product hab)
    (jones_factor_constants_coprime hj hab)
  exact jones_no_link_across_factors hj ha hb hab pp sp pu sv link

#print axioms jones_factor_constants_coprime
#print axioms jones_no_link_across_factors
#print axioms jones_irreducible_of_order_cuts
end CunninghamChain
