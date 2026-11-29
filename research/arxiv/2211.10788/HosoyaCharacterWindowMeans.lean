import HosoyaPrivateCharacterClasses
import ThetaNaturalPrimeMeans

/-! Reduced-class averages of a prescribed Jacobi pattern. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Finset Filter PrimeObstruction
open Arxiv.«2501.03234».ThetaPeriodMeans Arxiv.«2501.03234».ThetaConditionalRows
open scoped Classical Topology

def pattern {ι : Type*} (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) (m r x : ℕ) : Prop :=
  Odd x ∧ x ≡ r [MOD m] ∧ ∀ i∈T,jacobiSym (a i:ℤ) x=s i

noncomputable def indicator (P : ℕ→Prop) (x : ℕ) : ℝ := if P x then 1 else 0

theorem pattern_period {ι : Type*} (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) {D m : ℕ}
    (r : ℕ) (hm : m∣D) (four : 4∣D) (period : ∀ i∈T,4*a i∣D) :
    OnMod D (indicator (pattern T a s m r)) := by
  intro n
  have e := Nat.mod_modEq n D
  have mod := e.of_dvd hm
  have parity : n%D %2=n%2 := e.of_dvd ((by decide : 2∣4).trans four)
  have odds : Odd (n%D) ↔ Odd n := by simp only [Nat.odd_iff,parity]
  have eq (o : Odd n) (i : ι) (hi : i∈T) := symbol_period
    (a:=(a i:ℤ)) (by simpa using period i hi) (odds.mpr o) o e
  suffices h : pattern T a s m r (n%D) ↔ pattern T a s m r n by simp [indicator,h]
  constructor
  · rintro ⟨o,cl,sign⟩
    exact ⟨odds.mp o,mod.symm.trans cl,fun i hi => (eq (odds.mp o) i hi).symm.trans (sign i hi)⟩
  · rintro ⟨o,cl,sign⟩
    exact ⟨odds.mpr o,mod.trans cl,fun i hi => (eq o i hi).trans (sign i hi)⟩

theorem mean_cells {ι : Type*} (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) {D : ℕ} [NeZero D]
    (m r : ℕ) (four : 4∣D) :
    unitMean D (indicator (pattern T a s m r)) =
      ((cell (baseClass (D:=D) m r) (fun i => unitSymbol (a i:ℤ)) s T).card:ℝ)/D.totient := by
  unfold unitMean
  congr 1
  have odd (u : (ZMod D)ˣ) : Odd (u:ZMod D).val :=
    (Nat.Coprime.of_dvd_right ((by decide : 2∣4).trans four) (ZMod.val_coe_unit_coprime u)).odd_of_right
  let A := cell (baseClass (D:=D) m r) (fun i => unitSymbol (a i:ℤ)) s T
  have eq (u : (ZMod D)ˣ) : u∈A ↔ pattern T a s m r (u:ZMod D).val := by
    rw [show u∈A ↔ _ from mem_cell _ _ _ _ u]
    simp only [pattern,odd,true_and,baseClass,unitSymbol]
  have pt (u : (ZMod D)ˣ) : indicator (pattern T a s m r) (u:ZMod D).val =
      if u∈A then (1:ℝ) else 0 := by simp only [indicator,eq]
  change _=(A.card:ℝ)
  simp_rw [pt]
  simp

theorem mean_base {D m : ℕ} [NeZero D] [NeZero m] (hm : m∣D) {r : ℕ} (cop : r.Coprime m) :
    (((univ.filter (baseClass (D:=D) m r)).card:ℕ):ℝ)/D.totient=1/(m.totient:ℝ) := by
  let f := indicator fun x => x ≡ r [MOD m]
  have hf : OnMod m f := by
    intro n
    have e := Nat.mod_modEq n m
    have iff : n%m ≡ r [MOD m] ↔ n ≡ r [MOD m] := ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
    simp [f,indicator,iff]
  have e := unitMean_lift hm hf
  have left : unitMean D f=(((univ.filter (baseClass (D:=D) m r)).card:ℕ):ℝ)/D.totient := by
    unfold unitMean
    congr 1
    exact Finset.sum_boole (baseClass (D:=D) m r) univ
  rw [←left,e,unitMean]
  have eq (u : (ZMod m)ˣ) : (u:ZMod m).val ≡ r [MOD m] ↔ u=ZMod.unitOfCoprime r cop := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
    rw [←ZMod.coe_unitOfCoprime r cop]
    exact Units.ext_iff.symm
  simp [f,indicator,eq]

#print axioms pattern_period
#print axioms mean_cells
#print axioms mean_base
end Arxiv.«2211.10788».HosoyaCharacterWindows
