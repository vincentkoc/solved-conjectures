import CunninghamJonesPrimaryRootSaturation

/-! All conjugates detect whether a reduced Jones remainder is divisible by two. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem finite_map_int {R : Type*} [CommRing R] (f : ℤ_[2] →+* R) (m j : ℕ) :
    (finiteModel m j).map f=(jonesSumPolynomial m j).map (Int.castRingHom R) := by
  rw [finiteModel,map_map]
  congr 1
  exact Subsingleton.elim _ _

def rootBound (P W : ℤ[X]) (s : ℕ) : Prop :=
  ∀ z∈(P.map (Int.castRingHom Dyadic)).roots, ‖atRoot z W‖≤radius s

theorem binary_divides_of_root_bound {a j : ℕ} (jp : 0<j) {W : ℤ[X]}
    (bound : rootBound (jonesSumPolynomial (4*a+2) j) W 1) :
    (jonesSumPolynomial (4*a+2) j).map (reduction 1)∣W.map (reduction 1) := by
  obtain ⟨h,d,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd jp.ne'
  let F := finiteModel (4*a+2) (2^h*d)
  let T := F.map PadicInt.toZMod
  let B : Binary := W.map (reduction 1)
  have fm : F.Monic := finite_monic jp
  have red : T=(jonesSumPolynomial (4*a+2) (2^h*d)).map (reduction 1) := finite_map_int _ _ _
  rw [←red]
  change T∣B
  by_cases zero : B=0
  · rw [zero];exact dvd_zero _
  apply (dvd_iff_normalizedFactors_le_normalizedFactors (fm.map _).ne_zero zero).mpr
  apply Multiset.le_iff_count.mpr
  intro g
  by_cases mem : g∈normalizedFactors T
  · obtain ⟨gi,gm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp mem
    have power := primary_power_of_root_bound odd mem (W:=W) (by
      intro z hz
      rw [finite_map_int] at hz
      simpa only [radius,pow_one,one_div] using bound z hz)
    let e := (normalizedFactors T).count g
    have div : g^e∣B := power
    have cmp := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero e gi.ne_zero) zero).mp div) g
    simpa only [normalizedFactors_pow,normalizedFactors_irreducible gi,gm.normalize_eq_self,
      Multiset.count_nsmul,Multiset.count_singleton_self,mul_one] using cmp
  · change (normalizedFactors T).count g≤(normalizedFactors B).count g
    rw [Multiset.count_eq_zero_of_notMem mem]
    exact Nat.zero_le _

theorem even_coefficients_of_root_bound {a j : ℕ} (jp : 0<j) {W : ℤ[X]}
    (deg : W.degree<(jonesSumPolynomial (4*a+2) j).degree)
    (bound : rootBound (jonesSumPolynomial (4*a+2) j) W 1) : C (2:ℤ)∣W := by
  have sub := binary_divides_of_root_bound jp bound
  change (jonesSumPolynomial (4*a+2) j).map (Int.castRingHom (ZMod 2))∣W.map (Int.castRingHom (ZMod 2)) at sub
  have zero : W.map (Int.castRingHom (ZMod 2))=0 := by
    by_contra nz
    have cmp := degree_le_of_dvd sub nz
    rw [((jonesSumPolynomial_shape _ _).2 jp).degree_map] at cmp
    exact deg.not_ge (cmp.trans degree_map_le)
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [coeff_map,coeff_zero,Int.coe_castRingHom] using congrArg (fun P : Binary => P.coeff k) zero

#print axioms binary_divides_of_root_bound
#print axioms even_coefficients_of_root_bound
end
end CunninghamChain.JonesFactorCounting
