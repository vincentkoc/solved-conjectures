import CunninghamJonesLocalFactorBudget

/-! Integral lifts of the dyadic irreducible factors and their binary coefficient signatures. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

noncomputable abbrev embedTwo : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom

private theorem lift_exists {j : ℕ} (hj : 0<j) (f : ↥(localFactors j)) :
    ∃ q : ℤ_[2][X], q.map embedTwo=f.val ∧ q.natDegree=f.val.natDegree ∧ q.Monic := by
  have data := local_properties hj f.property
  apply lifts_and_natDegree_eq_and_monic _ data.1
  exact (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_,data.2.2.2 i⟩,rfl⟩

noncomputable def integralFactor {j : ℕ} (hj : 0<j) (f : ↥(localFactors j)) := (lift_exists hj f).choose

theorem factor_spec {j : ℕ} (hj : 0<j) (f : ↥(localFactors j)) :
    (integralFactor hj f).map embedTwo=f.val ∧ (integralFactor hj f).natDegree=f.val.natDegree ∧
    (integralFactor hj f).Monic := (lift_exists hj f).choose_spec

noncomputable def signature {j : ℕ} (hj : 0<j) (K : ℕ) (f : ↥(localFactors j)) : Fin K → ZMod 2 :=
  fun i => PadicInt.toZMod ((integralFactor hj f).coeff i.val)

theorem reduction_equal {j K : ℕ} (hj : 0<j) {f g : ↥(localFactors j)}
    (fd : f.val.natDegree<K) (gd : g.val.natDegree<K) (same : signature hj K f=signature hj K g) :
    (integralFactor hj f).map PadicInt.toZMod=(integralFactor hj g).map PadicInt.toZMod := by
  ext i
  simp only [coeff_map]
  by_cases low : i<K
  · exact congrFun same ⟨i,low⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [(factor_spec hj f).2.1];omega),
      coeff_eq_zero_of_natDegree_lt (by rw [(factor_spec hj g).2.1];omega)]

theorem binary_resultant {A B : ℤ_[2][X]} (am : A.Monic) (bm : B.Monic) (pos : 0<A.natDegree)
    (eq : A.map PadicInt.toZMod=B.map PadicInt.toZMod) : (2:ℤ_[2])∣A.resultant B := by
  have deg := congrArg natDegree eq
  rw [am.natDegree_map,bm.natDegree_map] at deg
  have zero : PadicInt.toZMod (A.resultant B)=0 := by
    rw [←resultant_map_map,←eq,←deg,←am.natDegree_map PadicInt.toZMod]
    exact resultant_self_eq_zero _ (by rw [am.natDegree_map];omega)
  have mem := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr zero
  rwa [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at mem

#print axioms factor_spec
#print axioms reduction_equal
#print axioms binary_resultant
end CunninghamChain.JonesFactorCounting
