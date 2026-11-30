import HosoyaOddQuadraticFrobenius
import HosoyaOddCoprimeMotions

/-! A unit which changes the character at five while fixing the tested odd level. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open OddHosoyaAction Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def signLevel (m : ℕ) := 5*(11*m)
theorem five_dvd_signLevel (m : ℕ) : 5∣signLevel m := dvd_mul_right ..
theorem eleven_dvd_signLevel (m : ℕ) : 11∣signLevel m := (dvd_mul_right 11 m).trans (dvd_mul_left ..)
theorem dvd_signLevel (m : ℕ) : m∣signLevel m := (dvd_mul_left m 11).trans (dvd_mul_left ..)

private theorem cast_trans {n D d : ℕ} (h : D∣n) (k : d∣D) (x : ZMod n) :
    ZMod.castHom (k.trans h) (ZMod d) x=ZMod.castHom k (ZMod d) (ZMod.castHom h (ZMod D) x) :=
  RingHom.congr_fun (Subsingleton.elim _ ((ZMod.castHom k (ZMod d)).comp (ZMod.castHom h (ZMod D)))) x

theorem switch_unit {m : ℕ} (away : ¬5∣m) :
    ∃ u : (ZMod (signLevel m))ˣ,
      (unitAt (five_dvd_signLevel m) u).val=2 ∧
      (unitAt (eleven_dvd_signLevel m) u).val=1 ∧ unitAt (dvd_signLevel m) u=1 := by
  let D := 11*m
  have cop : Nat.Coprime 5 D := Nat.Coprime.mul_right (by decide : Nat.Coprime 5 11)
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr away)
  let E : ZMod (signLevel m) ≃+* ZMod 5 × ZMod D := ZMod.chineseRemainder cop
  let pair : (ZMod 5 × ZMod D)ˣ := Units.mkOfMulEqOne (2,1) (3,1) (Prod.ext (by decide : (2:ZMod 5)*3=1) (one_mul (1:ZMod D)))
  let u := (Units.mapEquiv E.toMulEquiv).symm pair
  have eq : E u.val=(2,1) := congrArg Units.val ((Units.mapEquiv E.toMulEquiv).apply_symm_apply pair)
  have left : ZMod.castHom (five_dvd_signLevel m) (ZMod 5) u.val=2 := by
    have same : ZMod.castHom (five_dvd_signLevel m) (ZMod 5)=(RingHom.fst _ _).comp E.toRingHom := Subsingleton.elim _ _
    exact (RingHom.congr_fun same _).trans (congrArg Prod.fst eq)
  have hd : D∣signLevel m := dvd_mul_left ..
  have right : ZMod.castHom hd (ZMod D) u.val=1 := by
    have same : ZMod.castHom hd (ZMod D)=(RingHom.snd _ _).comp E.toRingHom := Subsingleton.elim _ _
    exact (RingHom.congr_fun same _).trans (congrArg Prod.snd eq)
  have below (d : ℕ) (k : d∣D) : (unitAt (k.trans hd) u).val=1 := by
    change ZMod.castHom (k.trans hd) (ZMod d) u.val=1
    rw [cast_trans hd k,right,map_one]
  exact ⟨u,left,below 11 (dvd_mul_right ..),Units.ext (below m (dvd_mul_left ..))⟩

theorem sign_switch {m : ℕ} (away : ¬5∣m) :
    ∃ E : Motion (signLevel m) ≃ Motion (signLevel m), ∀ M,
      (E M).reduce (dvd_signLevel m)=M.reduce (dvd_signLevel m) ∧
      signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m) (E M)=
        -signProduct (five_dvd_signLevel m) (eleven_dvd_signLevel m) M := by
  obtain ⟨u,u5,u11,um⟩ := switch_unit away
  let g : Motion (signLevel m) := ⟨u,0,0⟩
  refine ⟨Equiv.mulRight g,fun M => ⟨?_,?_⟩⟩
  · change (M*g).reduce _=_
    apply Motion.ext
    · change unitAt _ (M.slope*u)=_
      unfold unitAt at um ⊢
      rw [map_mul,um,mul_one]
      rfl
    · simp [Motion.reduce,g]
    · simp [Motion.reduce,g]
  · have mult {p : ℕ} [Fact p.Prime] (h : p∣signLevel m) :
        Layer.cycloChar h (M.slope*u)=Layer.cycloChar h M.slope*quadraticChar (ZMod p) (unitAt h u).val := by
      simp [Layer.cycloChar,unitAt,map_mul]
    have two : quadraticChar (ZMod 5) 2= -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
    change Layer.cycloChar _ (M.slope*u)*Layer.cycloChar _ (M.slope*u)=_
    rw [mult,mult,u5,u11,two,map_one]
    unfold signProduct
    ring

#print axioms sign_switch
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
