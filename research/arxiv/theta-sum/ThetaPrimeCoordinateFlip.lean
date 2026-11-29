import ThetaPrimeCoordinateCRT

/-! Compatible involutions of the profinite unit group supported at a single prime. -/
namespace Arxiv.«2501.03234».ThetaPrimeCoordinateFlip
open Nat ThetaPrimeCoordinateCRT ThetaProfiniteUnits
noncomputable section

def unit {p n : ℕ} (hp : p.Prime) (hn : n≠0) : (ZMod n)ˣ :=
  let u : ZMod n := residue hp hn
  have h : u*u=1 := by
    simpa only [Nat.cast_mul,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr (square hp hn)
  ⟨u,u,h,h⟩

theorem restrict_unit {p m n : ℕ} (hp : p.Prime) (hm : m≠0) (hn : n≠0) (d : m∣n) :
    ZMod.unitsMap d (unit hp hn)=unit hp hm := by
  apply Units.ext
  change ZMod.castHom d (ZMod m) (residue hp hn : ZMod n)=(residue hp hm:ZMod m)
  rw [map_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (ThetaPrimeCoordinateCRT.compatible hp hm hn d)

def flip {p : ℕ} (hp : p.Prime) : G :=
  ⟨fun n => unit hp (Nat.factorial_ne_zero n),fun n => restrict_unit hp _ _ (Nat.factorial_dvd_factorial (Nat.le_succ n))⟩

theorem projection_eq {p : ℕ} (hp : p.Prime) (n : ℕ) : projection n (flip hp)=unit hp (Nat.factorial_ne_zero n) := rfl

theorem outside {p n : ℕ} (hp : p.Prime) (hn : n≠0) (hd : ¬p∣n) : unit hp hn=1 := by
  apply Units.ext
  change (residue hp hn:ZMod n)=1
  have H := (residues hp hn).2
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp).mpr (Or.inr hd)] at H
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr H

theorem at_prime {p : ℕ} (hp : p.Prime) : unit hp hp.ne_zero= -1 := by
  apply Units.ext
  change (residue hp hp.ne_zero:ZMod p)= -1
  have H := (residues hp hp.ne_zero).1
  rw [hp.factorization_self,pow_one] at H
  have E := (ZMod.natCast_eq_natCast_iff ..).mpr H
  simpa only [Nat.cast_sub hp.one_le,Nat.cast_one,ZMod.natCast_self,zero_sub,Units.val_neg,Units.val_one] using E

theorem involution {p : ℕ} (hp : p.Prime) : flip hp*flip hp=1 := by
  apply Subtype.ext;funext n;apply Units.ext
  exact (unit hp (Nat.factorial_ne_zero n)).val_inv

#print axioms restrict_unit
#print axioms outside
#print axioms at_prime
#print axioms involution
end
end Arxiv.«2501.03234».ThetaPrimeCoordinateFlip
