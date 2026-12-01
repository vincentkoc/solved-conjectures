import CunninghamJonesQuarticOddDiscriminants
import CunninghamJonesQuarticShiftGroups
import CunninghamJonesSplittingGroupOrder
import CunninghamJonesCubicBankCriterion
import CunninghamJonesDiscriminantFieldDivisor
import CunninghamJonesActualDiscriminantDegree

/-! The joint cubic resolvent and its quadratic character field split in the quartic compositum. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset JonesJointFields JonesDiscriminantRank JonesCubicShifts
open scoped Classical
noncomputable section

def fibre (u k : ℕ) := rationalJones 4 (2*u+1) k
def resolvent (u k : ℕ) := QuarticGalois.resolvent (constant u k:ℚ)

theorem constant_range (u k : ℕ) : 1<constant u k ∧ constant u k≠12 := by
  have raw := constant_relation u k
  rw [show 2*u+1+2*k=(2*u+2*k)+1 by omega,pow_succ] at raw
  have pos : 0<(2:ℤ)^(2*u+2*k) := by positivity
  omega

theorem fibre_data (u k : ℕ) : Irreducible (fibre u k) ∧ (fibre u k).natDegree=4 ∧
    Function.Bijective (MulAction.toPermHom (fibre u k).Gal ((fibre u k).rootSet (fibre u k).SplittingField)) := by
  obtain ⟨big,exc⟩ := constant_range u k
  have irr : Irreducible (fibre u k) := (jones_quartic_irreducible_iff (by omega : 0<constant u k)).mpr exc
  have deg : (fibre u k).natDegree=4 := (rational_shape (n:=4) (by decide) (2*u+1) k).2.1
  have size : Module.finrank ℚ (fibre u k).SplittingField=24 :=
    (QuarticGalois.positive_shift_group (by omega) (by omega) exc).1
  exact ⟨irr,deg,JonesMonodromy.symmetric_of_splitting_degree irr.separable (by rw [size,deg];decide)⟩

theorem resolvent_data (u k : ℕ) : Irreducible (resolvent u k) ∧ (resolvent u k).natDegree=3 ∧
    (resolvent u k).discr=(disc u k:ℚ) := by
  obtain ⟨big,exc⟩ := constant_range u k
  have irr := QuarticGalois.resolvent_irreducible (m:=(constant u k:ℤ)) (by omega) (by omega) (by omega)
  refine ⟨by exact_mod_cast irr,(QuarticGalois.resolvent_shape _).2,?_⟩
  let c := (constant u k:ℚ)
  have mon := (QuarticGalois.resolvent_shape c).1
  have deg : (QuarticGalois.resolvent c).degree=3 := by
    rw [degree_eq_natDegree mon.ne_zero,(QuarticGalois.resolvent_shape c).2];rfl
  change (QuarticGalois.resolvent c).discr=_
  rw [discr_of_degree_eq_three deg]
  norm_num [QuarticGalois.resolvent,disc,QuarticGalois.discriminant,c,coeff_X,coeff_X_pow,coeff_C,coeff_C_mul,coeff_one]
  ring

theorem bank_inputs (u : ℕ) (A : Finset ℕ)
    (free : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k∈B,disc u k)) :
    let G := (∏ k∈A,fibre u k).Gal
    let Q := ∏ k∈A,resolver ((resolvent u k).discr)
    3^A.card∣Nat.card G ∧ Nat.card Q.Gal=2^A.card ∧ ∃ q : G →* Q.Gal, Function.Surjective q := by
  dsimp only
  let P := ∏ k∈A,fibre u k
  let E := P.SplittingField
  let g := algebraMap ℚ E
  let R := ∏ k∈A,resolvent u k
  let Q := ∏ k∈A,resolver ((resolvent u k).discr)
  have nz : P≠0 := prod_ne_zero_iff.mpr (fun k _ => (fibre_data u k).1.ne_zero)
  have rs (k : ℕ) (hk : k∈A) : ((resolvent u k).map g).Splits := by
    have dv : fibre u k∣P := dvd_prod_of_mem _ hk
    have fsplit := (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero nz) (Polynomial.map_dvd _ dv)
    change (((jonesSumPolynomial (constant u k) 4).map (Int.castRingHom ℚ)).map g).Splits at fsplit
    rw [QuarticGalois.quartic_eq_jones,QuarticGalois.map_quartic] at fsplit
    rw [resolvent,QuarticGalois.map_resolvent]
    obtain ⟨F⟩ := QuarticGalois.four_of_splits fsplit
    obtain ⟨a,b,c⟩ := F.resolvent_sums
    have factor : (X-C F.u)*(X-C F.v)*(X-C F.w)=QuarticGalois.resolvent (g (constant u k:ℚ)) := by
      calc
        _ = X^3-C (F.u+F.v+F.w)*X^2+C (F.u*F.v+F.u*F.w+F.v*F.w)*X-C (F.u*F.v*F.w) := by
          simp only [map_add,map_mul];ring
        _ = _ := by rw [a,b,c];simp [QuarticGalois.resolvent];ring
    rw [←factor]
    exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have hR : Fact ((R.map g).Splits) := ⟨by dsimp [R];rw [Polynomial.map_prod];exact Splits.prod rs⟩
  have hQ : Fact ((Q.map g).Splits) := ⟨by
    dsimp [Q];rw [Polynomial.map_prod];apply Splits.prod
    intro k hk
    have mon : (resolvent u k).Monic := (QuarticGalois.resolvent_shape _).1
    rw [map_resolver,←monic_discr_map mon
      ((resolvent_data u k).2.1.trans_gt (by decide)) g]
    exact splits_resolver (split_discr_square (mon.map g) (rs k hk))⟩
  have ind (B : Finset ℕ) (sub : B⊆A) (ne : B.Nonempty) : ¬IsSquare (∏ k∈B,(resolvent u k).discr) := by
    simpa only [(resolvent_data u _).2.2,←Int.cast_prod,Rat.isSquare_intCast_iff] using free B sub ne
  have two := divisor_of_independent_discriminants (f:=resolvent u) (A:=A) (fun k _ => (QuarticGalois.resolvent_shape _).1)
    (fun k _ => (resolvent_data u k).2.1.trans_gt (by decide)) ind
  have six := ((cubic_bank_criterion (resolvent u) A (fun k _ => (resolvent_data u k).1)
    (fun k _ => (resolvent_data u k).2.1)).mp two).2
  have rmap := @Gal.restrict_surjective ℚ _ R E _ _ hR (SplittingField.instNormal P)
  have dv := Subgroup.card_dvd_of_surjective _ rmap
  change Nat.card R.Gal∣Nat.card P.Gal at dv
  have rc : Nat.card R.Gal=6^A.card := (splitting_rank_eq_card R).symm.trans six
  rw [rc] at dv
  refine ⟨(pow_dvd_pow_of_dvd (by decide : 3∣6) A.card).trans dv,
    (splitting_rank_eq_card Q).symm.trans (resolver_degree ind),?_⟩
  exact ⟨@Gal.restrict ℚ _ Q E _ _ hQ,@Gal.restrict_surjective ℚ _ Q E _ _ hQ (SplittingField.instNormal P)⟩

#print axioms bank_inputs
end
end CunninghamChain.JonesQuarticBanks
