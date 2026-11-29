import ThetaHardyPrimeTranslations
import ThetaHardyCRTParityTest

/-! Evaluate a Hardy row and its residue under translation of one prime coordinate. -/
noncomputable section
namespace Arxiv.«2501.03234».ThetaHardyTranslatedRows
open ThetaHardyPrimeTranslations ThetaHardyAffineParity ThetaHardyPowerFunction
open ThetaHaarUnitLevel ThetaProfiniteUnits ThetaHardyPowerPeriods ThetaCotangentTriangle

lemma unit_reduce {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n) (x : G) :
    ZMod.unitsMap h (reduction n x)=reduction m x := by
  have l := Nat.le_of_dvd (NeZero.pos n) h
  let d (k : ℕ) [NeZero k] := Nat.dvd_factorial (NeZero.pos k) (le_refl k)
  change ZMod.unitsMap h (ZMod.unitsMap (d n) (projection n x))=ZMod.unitsMap (d m) (projection m x)
  rw [← projection_restrict x l]
  exact (DFunLike.congr_fun (ZMod.unitsMap_comp h (d n)) _).trans
    (DFunLike.congr_fun (ZMod.unitsMap_comp (d m) (Nat.factorial_dvd_factorial l)) _).symm

lemma val_coprime {p : ℕ} (hp : p.Prime) (v : (ZMod p)ˣ) : (v:ZMod p).val.Coprime p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact (ZMod.isUnit_iff_coprime _ _).mp (by simpa only [ZMod.natCast_zmod_val] using v.isUnit)

def shift {p : ℕ} (hp : p.Prime) (v : (ZMod p)ˣ) : G :=
  move hp (val_coprime hp v)
lemma at_p {p : ℕ} [NeZero p] (hp : p.Prime) (v : (ZMod p)ˣ) : reduction p (shift hp v)=v := by
  apply Units.ext
  exact (local_val hp (val_coprime hp v)).trans (ZMod.natCast_zmod_val _)

def rowIndex (u b : ℕ) [NeZero b] (x : G) : ℕ :=
  ((u:ZMod b)*((reduction b x)⁻¹ : (ZMod b)ˣ)).val

lemma restrict_index {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n) (u : ℕ) (x : G) :
    (rowIndex u n x:ZMod m)=(u:ZMod m)*((reduction m x)⁻¹ : (ZMod m)ˣ) := by
  rw [←unit_reduce h x,←map_inv,ZMod.unitsMap_val]
  have E := congrArg (ZMod.castHom h (ZMod m))
    (ZMod.natCast_zmod_val ((u:ZMod n)*(((reduction n x)⁻¹ : (ZMod n)ˣ) : ZMod n)))
  simpa only [rowIndex,map_mul,map_natCast,ZMod.castHom_apply] using E

lemma sign {b : ℕ} [NeZero b] (hb : 1<b) (u : ℕ) (x : G) :
    cylindrical (u,b) x = -(parity (rowIndex u b x):ℝ) := by
  unfold cylindrical
  rw [cylinder_eq (local_period (u,b))]
  simp only [rowSign,show b≠1 by omega,if_false,reciprocalSign,ZMod.natCast_zmod_val,
    ZMod.inv_coe_unit,rowIndex,parity,neg_one_pow_eq_ite,Nat.even_iff]
  split_ifs <;> norm_num at * <;> omega

lemma fixed_row {p b : ℕ} [NeZero b] (hp : p.Prime) (hc : ¬p∣b) (u : ℕ) (x : G) (v : (ZMod p)ˣ) :
    cylindrical (u,b) (shift hp v*x)=cylindrical (u,b) x := by
  unfold cylindrical
  rw [cylinder_eq (local_period (u,b)),cylinder_eq (local_period (u,b)),map_mul]
  rw [show reduction b (shift hp v)=1 from away hp (val_coprime hp v) hc,one_mul]

#print axioms restrict_index
#print axioms sign
#print axioms fixed_row
end Arxiv.«2501.03234».ThetaHardyTranslatedRows
