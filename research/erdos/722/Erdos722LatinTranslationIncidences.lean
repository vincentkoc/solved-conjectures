import Erdos722LatinFixedDirections
import Erdos722LatinCubeCount

/-! # Incidences between Latin cubes and translations of a prescribed support -/
namespace Erdos722.FourSymbolTranslations
open Equiv Finset LatinFillings
open scoped Classical
noncomputable section

abbrev Mask := S → Bool

def mask (u : Word) : Mask := fun j => u j != 0
abbrev DirectionsOf (m : Mask) := {u : Word // mask u=m}

def multiplicity (m : Mask) (q : Quasigroup) :=
  Nat.card {u : DirectionsOf m // ShiftFixed u.val q}

private theorem mask_preserved (f : S → Perm S) (u : Word) :
    mask (wordDirections f u)=mask u := by
  funext j
  change (directions (f j) (u j) != 0)=(u j != 0)
  have zero : directions (f j) (u j)=0 ↔ u j=0 := by
    constructor
    · intro h
      exact (directions (f j)).injective (h.trans (directions_zero _).symm)
    · rintro h
      rw [h,directions_zero]
  apply Bool.eq_iff_iff.mpr
  simpa only [bne_iff_ne] using not_congr zero

def onDirections (f : S → Perm S) (m : Mask) : Perm (DirectionsOf m) :=
  (wordDirections f).subtypeEquiv (fun u => by simp only [mask_preserved])

theorem multiplicity_relabel (f : S → Perm S) (m : Mask) (q : Quasigroup) :
    multiplicity m (relabel q f)=multiplicity m q := by
  symm
  apply Nat.card_congr
  exact (onDirections f m).subtypeEquiv (fun u => (relabel_fixed_iff f u.val q).symm)

private def charts (v : Symbol × (Axis × Axis × Axis)) : S → Perm S :=
  ![v.2.1.val.symm,v.2.2.1.val.symm,v.2.2.2.val.symm,swap 0 v.1]

private theorem chart_eq (q : Reduced) (v : Symbol × (Axis × Axis × Axis)) :
    normalization.symm (q,v)=relabel q.val (charts v) := by
  apply Subtype.ext
  funext x y z
  rfl

theorem normalization_sum (m : Mask) :
    (∑ q : Quasigroup, multiplicity m q)=864*∑ q : Reduced, multiplicity m q.val := by
  have mass (v : CubeParameters) :
      multiplicity m (normalization.symm v)=multiplicity m v.1.val := by
    obtain ⟨q,v⟩ := v
    rw [chart_eq,multiplicity_relabel]
  calc
    _=∑ v : CubeParameters, multiplicity m (normalization.symm v) :=
      (normalization.symm.sum_comp _).symm
    _=∑ v : CubeParameters, multiplicity m v.1.val := sum_congr rfl (fun v _ => mass v)
    _=_ := by
      have card : Fintype.card Axis=6 := by rw [←Nat.card_eq_fintype_card,axis_card]
      simp [Fintype.sum_prod_type,card,Finset.mul_sum]

private def swapIncidences (m : Mask) :
    (Σ q : Quasigroup, {u : DirectionsOf m // ShiftFixed u.val q}) ≃
      (Σ u : DirectionsOf m, {q : Quasigroup // ShiftFixed u.val q}) where
  toFun x := ⟨x.2.val,⟨x.1,x.2.prop⟩⟩
  invFun x := ⟨x.2.val,⟨x.1,x.2.prop⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem incidence_count (v : Word) :
    Nat.card (DirectionsOf (mask v))*Nat.card {q // ShiftFixed v q} =
      864*∑ q : Reduced, multiplicity (mask v) q.val := by
  have fixed (u : DirectionsOf (mask v)) :
      Nat.card {q // ShiftFixed u.val q}=Nat.card {q // ShiftFixed v q} := by
    apply same_support_count
    intro j
    have h := congrFun u.prop j
    change (u.val j != 0)=(v j != 0) at h
    simpa only [ne_eq, bne_iff_ne, not_iff_not] using (show (u.val j != 0)=true ↔ (v j != 0)=true by rw [h])
  have eq := Nat.card_congr (swapIncidences (mask v))
  rw [Nat.card_sigma,Nat.card_sigma] at eq
  change (∑ q : Quasigroup, multiplicity (mask v) q)=_ at eq
  rw [normalization_sum] at eq
  simpa only [fixed,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id] using eq.symm

#print axioms Mask
#print axioms mask
#print axioms DirectionsOf
#print axioms multiplicity
#print axioms onDirections
#print axioms multiplicity_relabel
#print axioms normalization_sum
#print axioms incidence_count
end
end Erdos722.FourSymbolTranslations
