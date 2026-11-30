import CunninghamJonesQuarticQuadraticField
import CunninghamJonesQuarticExtensionTest
import CunninghamJonesQuarticVieta
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! A nonsquare discriminant and the irreducible resolvent force splitting degree twenty-four. -/
namespace CunninghamChain.QuarticGalois
open Polynomial Module IntermediateField
open scoped IntermediateField
noncomputable section

theorem twentyfour_dvd {m : ℤ} (qi : Irreducible (quartic (m:ℚ))) (ri : Irreducible (resolvent (m:ℚ))) :
    24 ∣ finrank ℚ (quartic (m:ℚ)).SplittingField := by
  let E := (quartic (m:ℚ)).SplittingField
  let a := algebraMap ℚ E (m:ℚ)
  have split : (quartic a).Splits := by
    rw [←map_quartic (algebraMap ℚ E) (m:ℚ)]
    exact SplittingField.splits _
  obtain ⟨F⟩ := four_of_splits split
  let x := (F.u-F.v)*(F.v-F.w)*(F.w-F.u)
  have sq : x^2=algebraMap ℚ E (discriminant m : ℚ) := by
    simpa only [a,discriminant,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      map_sub,map_add,map_mul,map_pow,_root_.map_ofNat] using F.vandermonde_square
  let L : IntermediateField ℚ E := ℚ⟮x⟯
  have two : finrank ℚ L=2 := square_field_degree (discriminant_nonsquare m) sq
  obtain ⟨nq,nr⟩ := no_small_field_root two qi ri
  have irr := irreducible_of_no_roots nq nr
  have ext : ((quartic (algebraMap ℚ L (m:ℚ))).map (algebraMap L E)).Splits := by
    rw [map_quartic,←IsScalarTower.algebraMap_apply]
    exact split
  have four := irr.natDegree_dvd_finrank ext
  rw [(quartic_shape _).2] at four
  have eight : 8 ∣ finrank ℚ E := by
    rw [←Module.finrank_mul_finrank ℚ L E,two]
    exact Nat.mul_dvd_mul_left 2 four
  have root : aeval F.u (resolvent (m:ℚ))=0 := by
    rw [←eval_map_algebraMap,map_resolvent];exact F.resolvent_zero
  have three := degree_dvd_of_root ri (resolvent_shape _).1 root
  rw [(resolvent_shape _).2] at three
  exact (by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd three eight

theorem full_action {m : ℤ} (qi : Irreducible (quartic (m:ℚ))) (ri : Irreducible (resolvent (m:ℚ))) :
    let P := quartic (m:ℚ)
    letI : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) := ⟨SplittingField.splits P⟩
    finrank ℚ P.SplittingField=24 ∧ Function.Bijective (Gal.galActionHom P P.SplittingField) := by
  classical
  let P := quartic (m:ℚ)
  let E := P.SplittingField
  let _ : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  let h := Gal.galActionHom P E
  have inj := Gal.galActionHom_injective P E
  have deg : Fintype.card (P.rootSet E)=4 :=
    (card_rootSet_eq_natDegree qi.separable (SplittingField.splits P)).trans (quartic_shape _).2
  have all : Nat.card (Equiv.Perm (P.rootSet E))=24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,deg];decide
  have count : Nat.card P.Gal=finrank ℚ E := Gal.card_of_separable qi.separable
  have upper := Nat.card_le_card_of_injective h inj
  rw [count,all] at upper
  have lower := Nat.le_of_dvd (Module.finrank_pos (R:=ℚ) (M:=E)) (twentyfour_dvd qi ri)
  have exactDegree := le_antisymm upper lower
  exact ⟨exactDegree,(Nat.bijective_iff_injective_and_card h).mpr ⟨inj,count.trans (exactDegree.trans all.symm)⟩⟩

#print axioms twentyfour_dvd
#print axioms full_action
end
end CunninghamChain.QuarticGalois
