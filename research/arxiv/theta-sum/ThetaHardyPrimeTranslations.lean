import ThetaHaarUnitLevel

/-! Profinite units supported at one prime, with any chosen nonzero residue at that prime. -/
noncomputable section
namespace Arxiv.«2501.03234».ThetaHardyPrimeTranslations
open Nat ThetaProfiniteUnits ThetaHaarUnitLevel ThetaPrimeCoordinateCRT

def representative {p n : ℕ} (hp : p.Prime) (hn : n≠0) (j : ℕ) : ℕ :=
  (Nat.chineseRemainder ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)) j 1).val

lemma specs {p n : ℕ} (hp : p.Prime) (hn : n≠0) (j : ℕ) :
    representative hp hn j ≡ j [MOD ordProj[p] n] ∧ representative hp hn j ≡ 1 [MOD ordCompl[p] n] :=
  (Nat.chineseRemainder _ _ _).prop

lemma coprime {p n j : ℕ} (hp : p.Prime) (hn : n≠0) (hj : j.Coprime p) :
    (representative hp hn j).Coprime n := by
  have a := (specs hp hn j).1.gcd_eq
  have b := (specs hp hn j).2.gcd_eq
  have A : (representative hp hn j).Coprime (ordProj[p] n) := by
    rw [Nat.coprime_iff_gcd_eq_one,a]
    exact (hj.pow_right _).gcd_eq_one
  have B : (representative hp hn j).Coprime (ordCompl[p] n) := by
    rw [Nat.coprime_iff_gcd_eq_one,b,Nat.gcd_one_left]
  have T := A.mul_right B
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at T

def component {p n j : ℕ} (hp : p.Prime) (hn : n≠0) (hj : j.Coprime p) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime _ (coprime hp hn hj)

lemma compat {p m n j : ℕ} (hp : p.Prime) (hm : m≠0) (hn : n≠0) (hj : j.Coprime p) (h : m∣n) :
    ZMod.unitsMap h (component hp hn hj)=component hp hm hj := by
  obtain ⟨a,b⟩ := parts (p:=p) hn h
  have sm := specs hp hm j
  have sn := specs hp hn j
  have H := glue hp hm ((sn.1.of_dvd a).trans sm.1.symm) ((sn.2.of_dvd b).trans sm.2.symm)
  apply Units.ext
  simp only [ZMod.unitsMap_val,component,ZMod.coe_unitOfCoprime,ZMod.cast_natCast h]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr H

def move {p j : ℕ} (hp : p.Prime) (hj : j.Coprime p) : G :=
  ⟨fun n => component hp (Nat.factorial_ne_zero n) hj,fun n => compat hp _ _ hj (Nat.factorial_dvd_factorial (Nat.le_succ n))⟩

lemma reduce {p j n : ℕ} [NeZero n] (hp : p.Prime) (hj : j.Coprime p) :
    reduction n (move hp hj)=component hp (NeZero.ne n) hj :=
  compat hp _ _ hj (Nat.dvd_factorial (NeZero.pos n) le_rfl)

theorem away {p j n : ℕ} [NeZero n] (hp : p.Prime) (hj : j.Coprime p) (hn : ¬p∣n) :
    reduction n (move hp hj)=1 := by
  rw [reduce]
  apply Units.ext
  change (representative hp (NeZero.ne n) j:ZMod n)=1
  have H := (specs hp (NeZero.ne n) j).2
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hn)] at H
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr H

theorem local_val {p j : ℕ} [NeZero p] (hp : p.Prime) (hj : j.Coprime p) :
    (reduction p (move hp hj) : ZMod p)=j := by
  rw [reduce]
  change (representative hp (NeZero.ne p) j:ZMod p)=j
  have H := (specs hp (NeZero.ne p) j).1
  rw [hp.factorization_self,pow_one] at H
  exact (ZMod.natCast_eq_natCast_iff ..).mpr H

#print axioms away
#print axioms local_val
end Arxiv.«2501.03234».ThetaHardyPrimeTranslations
