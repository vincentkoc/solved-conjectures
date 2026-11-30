import CunninghamJonesShiftedParameterBank
import CunninghamJonesProductDegreeUpper

/-! The same product-degree upper bound holds on every characteristic-zero coefficient fibre. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section

theorem integral_shift_shape {n : ℕ} (hn : 0<n) (k : ℕ) :
    (shiftedPencil n k).Monic ∧ (shiftedPencil n k).natDegree=n := by
  have sh := geom_shape (K:=ℚ) n
  have deg : ((geom ℚ n).map (C : ℚ →+* ℚ[X])).natDegree=n := (sh.1.natDegree_map _).trans sh.2
  refine ⟨(sh.1.map _).sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rw [deg];exact hn))),
    natDegree_sub_C.trans deg⟩

theorem mapped_bank_bounds {F : Type*} [Field F] [CharZero F] (h : ℚ[X] →+* F)
    {n : ℕ} (hn : 0<n) (A : Finset ℕ) :
    let f := (shiftedBank n A).map h
    f.Monic ∧ f.natDegree=A.card*n ∧ Module.finrank F f.SplittingField≤n.factorial^A.card := by
  let a (k : ℕ) := (shiftedPencil n k).map h
  have shape (k : ℕ) : (a k).Monic ∧ (a k).natDegree=n :=
    ⟨(integral_shift_shape hn k).1.map _,((integral_shift_shape hn k).1.natDegree_map _).trans
      (integral_shift_shape hn k).2⟩
  have eq : (shiftedBank n A).map h=∏ k∈A,a k := Polynomial.map_prod ..
  rw [eq]
  refine ⟨monic_prod_of_monic _ _ (fun k _ => (shape k).1),?_,?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun k _ => (shape k).1)]
    simp [(shape _).2]
  · exact (product_degree_upper a A).trans (by simp [(shape _).2])

theorem fraction_factor {R : ℚ[X][X]} (mon : R.Monic) (pos : 0<R.natDegree) :
    ∃ H : ℚ[X][X], H.Monic ∧ H∣R ∧ 0<H.natDegree ∧
      Irreducible (H.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
  let j := algebraMap ℚ[X] (RatFunc ℚ)
  have pos' : 0<(R.map j).natDegree := mon.natDegree_map j ▸ pos
  have nonunit : ¬IsUnit (R.map j) := fun h => (ne_of_gt pos') (natDegree_eq_zero_of_isUnit h)
  obtain ⟨g,mg,ig,dv⟩ := exists_monic_irreducible_factor (R.map j) nonunit
  obtain ⟨H,hH⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc ℚ) mon dv
  rw [mg.leadingCoeff,C_1,mul_one] at hH
  have mh := (RatFunc.algebraMap_injective ℚ).monic_map_iff.mpr (hH ▸ mg)
  have divide := mon.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc ℚ) mh (by rwa [hH])
  refine ⟨H,mh,divide,?_,by rwa [hH]⟩
  rw [←mh.natDegree_map (algebraMap ℚ[X] (RatFunc ℚ)),hH]
  exact ig.natDegree_pos

#print axioms mapped_bank_bounds
#print axioms fraction_factor
end
end CunninghamChain.JonesJointFields
