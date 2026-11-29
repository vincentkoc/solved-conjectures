import ThetaPrimeCoordinateFlip
import ThetaHaarSecondMomentTransfer

/-! Evaluation of a profinite unit at arbitrary positive levels. -/
namespace Arxiv.«2501.03234».ThetaHaarUnitLevel
open MeasureTheory ThetaProfiniteUnits ThetaPrimeCoordinateFlip ThetaPeriodMeans
noncomputable section

def reduction (m : ℕ) [NeZero m] : G →* (ZMod m)ˣ :=
  (ZMod.unitsMap (Nat.dvd_factorial (NeZero.pos m) le_rfl)).comp (projection m)

theorem val (m : ℕ) [NeZero m] (x : G) :
    (reduction m x : ZMod m).val=(projection m x : ZMod m.factorial).val%m := by
  letI : NeZero m.factorial := ⟨Nat.factorial_ne_zero _⟩
  let d := Nat.dvd_factorial (NeZero.pos m) le_rfl
  change (ZMod.unitsMap d (projection m x):ZMod m).val=_
  rw [ZMod.unitsMap_val,←ZMod.natCast_zmod_val (projection m x:ZMod m.factorial),ZMod.cast_natCast d,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem cylinder_eq {m : ℕ} [NeZero m] {g : ℕ → ℝ} (hg : OnMod m g) (x : G) :
    cylinder m g x=g (reduction m x : ZMod m).val := by rw [val,hg];rfl

theorem flip_reduce {m p : ℕ} [NeZero m] (hp : p.Prime) : reduction m (flip hp)=unit hp (NeZero.ne m) :=
  restrict_unit hp _ _ (Nat.dvd_factorial (NeZero.pos m) le_rfl)

theorem fixed {m p : ℕ} [NeZero m] (hp : p.Prime) (hd : ¬p∣m) {g : ℕ → ℝ} (hg : OnMod m g) (x : G) :
    cylinder m g (flip hp*x)=cylinder m g x := by
  rw [cylinder_eq hg,cylinder_eq hg,map_mul,flip_reduce hp,outside hp _ hd,one_mul]

theorem negative {p : ℕ} [Fact p.Prime] : reduction p (flip (Fact.out (p:=p.Prime)))= -1 :=
  (flip_reduce _).trans (at_prime _)

#print axioms cylinder_eq
#print axioms fixed
#print axioms negative
end
end Arxiv.«2501.03234».ThetaHaarUnitLevel
