import CunninghamJonesQuinticLowDegreeReduction
import CunninghamJonesQuinticResolventElement
import CunninghamJonesQuinticDyadicLift
import CunninghamJonesDyadicSpecialization

/-! The actual Jones splitting field contains a sextic-resolvent element
and has a Galois automorphism of order divisible by four. -/
namespace CunninghamChain.QuinticRunge
open Polynomial Module JonesFactorCounting
open scoped Classical
noncomputable section

abbrev quintic (t : ℕ) := (jonesSumPolynomial (jonesConstant t) 5).map (Int.castRingHom ℚ)

theorem quintic_separable {t : ℕ} (odd : Odd t) : (quintic t).Separable := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four odd
  have z := (finite_jones_maps t 5).1
  rw [ha] at z
  have sw := finite_local_squarefree (a:=a) (j:=5) (by decide)
  rw [z] at sw
  apply (separable_map (algebraMap ℚ ℚ_[2])).mp
  unfold quintic
  rw [Polynomial.map_map]
  have ri : (algebraMap ℚ ℚ_[2]).comp (Int.castRingHom ℚ)=Int.castRingHom ℚ_[2] := Subsingleton.elim _ _
  rw [ri]
  simpa [localJones,ha] using PerfectField.separable_iff_squarefree.mpr sw

theorem field_witnesses {t : ℕ} (odd : Odd t) :
    3∣finrank ℚ (quintic t).SplittingField ∧ ∃ σ : (quintic t).Gal,4∣orderOf σ := by
  classical
  let f := jonesSumPolynomial (jonesConstant t) 5
  let P := quintic t
  let E := P.SplittingField
  let _ : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have fm : f.Monic := (jonesSumPolynomial_shape ..).2 (by decide)
  have pm : P.Monic := fm.map _
  have pd : P.natDegree=5 := (fm.natDegree_map _).trans (jonesSumPolynomial_shape ..).1
  have sep : P.Separable := quintic_separable odd
  let _ : Fact P.Separable := ⟨sep⟩
  have split := SplittingField.splits P
  have eq : P.map (algebraMap ℚ E)=f.map (Int.castRingHom E) := by
    change (f.map _).map _=_
    rw [Polynomial.map_map];congr 1
  have roots : Fintype.card (P.rootSet E)=5 := (card_rootSet_eq_natDegree sep split).trans pd
  let enumerate := (Fintype.equivFinOfCardEq roots).symm
  let value := fun i : Fin 5 => (enumerate i).val
  have inj : Function.Injective value := Subtype.val_injective.comp enumerate.injective
  have he (i : Fin 5) : fiveVal (jonesConstant t:E) (value i)=0 := by
    have root := pm.mem_rootSet.mp (enumerate i).property
    change aeval (value i) P=0 at root
    rw [←eval_map_algebraMap,eq] at root
    simpa [f,jonesSumPolynomial,Finset.sum_range_succ,fiveVal,add_assoc] using root
  have distinct {i j : Fin 5} (ne : i≠j) : value i≠value j := fun e => ne (inj e)
  obtain ⟨y,hy⟩ := resolvent_element (he 0) (he 1) (he 2) (he 3) (distinct (by decide))
    (distinct (by decide)) (distinct (by decide)) (distinct (by decide)) (distinct (by decide)) (distinct (by decide))
  refine ⟨three_dvd_jones_resolvent t odd (jonesConstant t) rfl hy,?_⟩
  have m0 : (jonesConstant t : ZMod 2)=0 := by
    unfold jonesConstant
    rw [Nat.cast_mul, Nat.cast_ofNat, show (2:ZMod 2)=0 by decide, zero_mul]
  have binary : f.map (Int.castRingHom (ZMod 2))=X*fifthUnity (ZMod 2) := by
    simp only [f,jonesSumPolynomial,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_pow, Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,m0,Polynomial.C_0,fifthUnity]
    norm_num <;>
    ring
  let _ : IsGalois ℚ E := by
    change IsGalois ℚ P.SplittingField
    have transport (a b : Algebra ℚ E) : @IsSplittingField ℚ E _ _ a P → @IsSplittingField ℚ E _ _ b P := by
      rw [Subsingleton.elim a b]; exact id
    let _ : IsSplittingField ℚ E P := transport _ _ (IsSplittingField.splittingField P)
    exact IsGalois.of_separable_splitting_field sep
  apply four_divides_order_lift E f fm (eq ▸ sep.map) (eq ▸ split) binary

#print axioms quintic_separable
#print axioms field_witnesses
end
end CunninghamChain.QuinticRunge
