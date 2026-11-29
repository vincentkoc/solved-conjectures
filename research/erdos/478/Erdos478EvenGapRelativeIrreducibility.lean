import Erdos478EvenGapQuadraticObstruction

/-! Relative irreducibility of distinct even factorial gaps from their norm squareclasses. -/
namespace Erdos478.EvenGapPolynomial
open Polynomial Module EvenGapNorm EvenGapRadicand
noncomputable section

theorem relative_gap_of_nonsquare {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    {s : ℕ} (hs : 0<s) (odd : Odd s) (cop : s.Coprime (finrank ℚ F))
    (hn : ¬IsSquare (radicand s:F)) :
    Irreducible ((fullGap s).map (algebraMap ℚ F)) := by
  let P := (fullGap s).map (algebraMap ℚ F)
  have hP : P.IsMonicOfDegree (2*s) :=
    ⟨((fullGap_degree hs).monic.natDegree_map _).trans (fullGap_degree hs).natDegree_eq,
      (fullGap_degree hs).monic.map _⟩
  have hh := half_degree F hs
  have hi : Irreducible (half F s) := by
    rw [←map_half (algebraMap ℚ F)]
    apply RootPairs.irreducible_map_coprime (half_degree ℚ hs).monic (half_irreducible hs)
    rwa [(half_degree ℚ hs).natDegree_eq]
  have full := irreducible_comp_square hh.monic hi (by rwa [hh.natDegree_eq,signed_constant F odd])
  have mon := hh.monic.comp (monic_X_pow 2) (by simp)
  obtain ⟨h,hm,hir,hd⟩ := exists_monic_irreducible_factor P (not_isUnit_of_natDegree_pos _
    (by rw [hP.natDegree_eq];omega))
  let : Fact (Irreducible h) := ⟨hir⟩
  let K := AdjoinRoot h
  let : FiniteDimensional F K := (AdjoinRoot.powerBasis hir.ne_zero).finite
  let x := AdjoinRoot.root h
  have hx : aeval x P=0 := by rw [AdjoinRoot.aeval_eq];exact AdjoinRoot.mk_eq_zero.mpr hd
  have hy : aeval (centered s x) ((half F s).comp (X^2))=0 := by
    rw [aeval_comp]
    simp only [map_pow,aeval_X]
    rw [←eval_map_algebraMap,map_half,centered,transform]
    rw [←eval_map_algebraMap] at hx
    simp only [P,fullGap,SplittingDensity.gapPoly,Polynomial.map_sub,descPochhammer_map,
      Polynomial.map_one,eval_sub,eval_one] at hx
    rw [hx,mul_zero]
  have min := minpoly.eq_of_irreducible_of_monic full hy mon
  have dv := minpoly.degree_dvd (IsIntegral.of_finite F (centered s x))
  have hK : finrank F K=h.natDegree := (AdjoinRoot.powerBasis hir.ne_zero).finrank
  rw [←min,natDegree_comp,hh.natDegree_eq,natDegree_X_pow,hK] at dv
  have le := Nat.le_of_dvd hir.natDegree_pos dv
  have eq := eq_of_monic_of_dvd_of_natDegree_le hm hP.monic hd
    (by rw [hP.natDegree_eq];omega)
  change Irreducible P
  rwa [eq]

attribute [-instance] DivisionRing.toRatAlgebra in
theorem irreducible_over_gap {r s : ℕ} (hr : 5≤r) (hs : 5≤s) (ro : Odd r) (so : Odd s)
    (cop : s.Coprime (2*r)) (diff : ¬IsSquare ((radicand r:ℚ)/(radicand s:ℚ)))
    [Fact (Irreducible (fullGap r))] :
    Irreducible ((fullGap s).map (AdjoinRoot.of (fullGap r))) := by
  let F := AdjoinRoot (fullGap r)
  have irr := fullGap_irreducible (show 0<r by omega)
  let : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis irr.ne_zero).finite
  have dim : finrank ℚ F=2*r := (AdjoinRoot.powerBasis irr.ne_zero).finrank.trans
    (fullGap_degree (show 0<r by omega)).natDegree_eq
  have root : aeval (AdjoinRoot.root (fullGap r)) (fullGap r)=0 := by
    rw [AdjoinRoot.aeval_eq];exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  apply relative_gap_of_nonsquare (F:=F) (by omega) so (dim ▸ cop)
  exact nonsquare_in_gap_field hr hs ro diff dim root

#print axioms relative_gap_of_nonsquare
#print axioms irreducible_over_gap
end
end Erdos478.EvenGapPolynomial
