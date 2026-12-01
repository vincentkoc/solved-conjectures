import CunninghamJonesTameSplittingModel

/-! An odd root of unity has an integral minimal polynomial with
irreducible binary reduction of the expected order degree. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial UniqueFactorizationMonoid IntermediateField
open scoped Classical
noncomputable section

theorem root_unit_norm {e : ℕ} (ep : 0<e) {z : Dyadic} (p : z^e=1) : ‖z‖=1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one ep.ne').mp
  rw [←norm_pow,p,norm_one,one_pow]

theorem cyclotomic_residue {e : ℕ} (odd : Odd e) {z : Dyadic} (prim : IsPrimitiveRoot z e) :
    ∃ A : DyadicPolynomial,A.Monic ∧ A.map embedTwo=minpoly ℚ_[2] z ∧
      Irreducible (A.map PadicInt.toZMod) ∧ A.natDegree=orderOf (2:ZMod e) := by
  let : NeZero (e:Dyadic) := ⟨Nat.cast_ne_zero.mpr odd.pos.ne'⟩
  let : NeZero (e:ZMod 2) := ⟨ZMod.natCast_ne_zero_iff_odd.mpr odd⟩
  let F := cyclotomic e ℤ_[2]
  let Q := minpoly ℚ_[2] z
  have zi := Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z
  have fm : F.Monic := cyclotomic.monic e _
  have qi : Irreducible Q := minpoly.irreducible zi
  have qm : Q.Monic := minpoly.monic zi
  have qd : Q∣F.map embedTwo := by
    apply minpoly.dvd
    rw [show F.map embedTwo=cyclotomic e ℚ_[2] from map_cyclotomic ..]
    simpa only [IsRoot,←eval_map_algebraMap,map_cyclotomic] using prim.isRoot_cyclotomic odd.pos
  have mem := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mpr ⟨qi,qm,qd⟩
  obtain ⟨ae,am,B,prod⟩ := integral_member fm mem
  let A := integralRepresentative Q
  have bm := am.of_mul_monic_left (prod ▸ fm)
  obtain ⟨g,gA,gF⟩ := residue_member_below fm mem
  have cyc : F.map PadicInt.toZMod=cyclotomic e (ZMod 2) := map_cyclotomic ..
  have gmem := cyc ▸ gF
  obtain ⟨gi,gm,gd⟩ := (Polynomial.mem_normalizedFactors_iff (am.map _).ne_zero).mp gA
  have square := (separable_cyclotomic e (ZMod 2)).squarefree
  have ab : A.map PadicInt.toZMod * B.map PadicInt.toZMod=cyclotomic e (ZMod 2) := by
    rw [←Polynomial.map_mul,←prod,cyc]
  have cop := IsRelPrime.of_squarefree_mul (ab ▸ square)
  have bounded (y : Dyadic) (hy : y∈(A.map closureMap).roots) : ‖y‖≤1 := by
    have rt := isRoot_of_mem_roots hy
    have fd : (A.map closureMap)∣cyclotomic e Dyadic :=
      (map_cyclotomic e closureMap : F.map closureMap=_) ▸ Polynomial.map_dvd closureMap (show A∣F from ⟨B,prod⟩)
    exact (root_unit_norm odd.pos (isRoot_cyclotomic_iff.mp (rt.dvd fd)).pow_eq_one).le
  have id := primary_power_identity am bm (by rwa [ae]) bounded gi gm gd cop.isCoprime
  rw [←prod,cyc] at id
  have count := Multiset.count_eq_one_of_mem ((squarefree_iff_nodup_normalizedFactors (cyclotomic_ne_zero e (ZMod 2))).mp square) gmem
  rw [count,pow_one] at id
  have degrees := natDegree_of_mem_normalizedFactors_cyclotomic (p:=2) (f:=1) (K:=ZMod 2) (by decide) odd.coprime_two_left gmem
  rw [←orderOf_units,ZMod.coe_unitOfCoprime] at degrees
  refine ⟨A,am,ae,by rwa [id],?_⟩
  rw [←am.natDegree_map PadicInt.toZMod,id]
  simpa only [pow_one,Nat.cast_ofNat] using degrees

#print axioms cyclotomic_residue
end
end CunninghamChain.JonesFactorCounting.TameFields
