import ThetaHardyTranslatedRows

/-! Canonical CRT representatives for the translated row and its alternating test. -/
noncomputable section
open Finset Nat
namespace Arxiv.«2501.03234».ThetaHardyPrimeOrbitRows
open ThetaHardyTranslatedRows ThetaHardyAffineParity ThetaHardyPowerFunction ThetaHaarUnitLevel
open ThetaHardyPrimeTranslations ThetaProfiniteUnits

def crt {p c : ℕ} (h : p.Coprime c) (u : ℕ) (a : ZMod c) (t : ℕ) :=
  (Nat.chineseRemainder h (u*t) a.val).val

lemma crt_spec {p c : ℕ} [NeZero p] [NeZero c] (h : p.Coprime c) (u : ℕ) (a : ZMod c) (t : ℕ) :
    crt h u a t<p*c ∧ (crt h u a t : ZMod c)=a ∧ crt h u a t%p=(u*t)%p := by
  obtain ⟨A,B⟩ := (Nat.chineseRemainder h (u*t) a.val).prop
  exact ⟨chineseRemainder_lt_mul h _ _ (NeZero.ne p) (NeZero.ne c),
    ((ZMod.natCast_eq_natCast_iff ..).mpr B).trans (ZMod.natCast_zmod_val a),A⟩

def old (u c : ℕ) [NeZero c] (x : G) : ZMod c := (u:ZMod c)*((reduction c x)⁻¹ : (ZMod c)ˣ)
def fresh (p : ℕ) [NeZero p] (x : G) (v : (ZMod p)ˣ) := (v*reduction p x)⁻¹
def test (p : ℕ) (x : G) := cylindrical (1,p) x

theorem identify {p c : ℕ} [NeZero p] [NeZero c] [NeZero (p*c)] (hp : p.Prime)
    (hpc : p.Coprime c) (u : ℕ) (x : G) (v : (ZMod p)ˣ) :
    rowIndex u (p*c) (shift hp v*x)=crt hpc u (old u c x) (fresh p x v : ZMod p).val := by
  let y := shift hp v*x
  let n := rowIndex u (p*c) y
  let w := fresh p x v
  have P := restrict_index (dvd_mul_right p c) u y
  have C := restrict_index (dvd_mul_left c p) u y
  have A : n ≡ u*(w:ZMod p).val [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    change (rowIndex u (p*c) y:ZMod p)=_
    simpa only [y,map_mul,at_p,fresh,w] using P
  have B : n ≡ (old u c x).val [MOD c] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [ZMod.natCast_zmod_val]
    have fixed : reduction c (shift hp v)=1 := away hp (val_coprime hp v) (hp.coprime_iff_not_dvd.mp hpc)
    simpa only [n,y,map_mul,fixed,one_mul,old] using C
  have e := Nat.chineseRemainder_modEq_unique hpc A B
  exact e.eq_of_lt_of_lt (ZMod.val_lt _) (crt_spec hpc u (old u c x) _).1

theorem signed {p c : ℕ} [NeZero p] [NeZero c] [NeZero (p*c)] (hp : p.Prime)
    (hpc : p.Coprime c) (u : ℕ) (x : G) (v : (ZMod p)ˣ) :
    cylindrical (u,p*c) (shift hp v*x)*test p (shift hp v*x)=
      (parity (crt hpc u (old u c x) (fresh p x v : ZMod p).val):ℝ)*parity (fresh p x v : ZMod p).val := by
  have big : 1<p*c := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos c))
  rw [test,sign big,sign hp.one_lt,neg_mul_neg,identify hp hpc]
  simp [rowIndex,map_mul,at_p,fresh]

#print axioms identify
#print axioms signed
end Arxiv.«2501.03234».ThetaHardyPrimeOrbitRows
