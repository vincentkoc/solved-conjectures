import HosoyaOddCyclotomicCharacters
import HosoyaOddLocalSurvival
/-! Quadratic characters on the primes at which an odd-primary test fails. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def slopeChar {l n : ℕ} [Fact l.Prime] (h : l∣n) (M : Motion n) : ℝ :=
  (Layer.cycloChar h M.slope:ℝ)

theorem slope_char_zero {l n : ℕ} [Fact l.Prime] [NeZero n] (odd : Odd l) (h : l∣n) :
    uniform (Motion n) (slopeChar h)=0 := by
  obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one' (F:=ZMod l) (by rw [ZMod.ringChar_zmod_n]; obtain ⟨k,hk⟩ := odd; omega)
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective h v
  let t : Motion n := ⟨u,0,0⟩
  have move (M : Motion n) : slopeChar h (t*M)= -slopeChar h M := by
    change ((quadraticChar (ZMod l) ((ZMod.unitsMap h (u*M.slope)).val):ℤ):ℝ)=_
    rw [map_mul,Units.val_mul,map_mul,hu,hv,neg_one_mul,Int.cast_neg]
    rfl
  have eq := Equiv.sum_comp (Equiv.mulLeft t) (slopeChar h)
  change (∑ M,slopeChar h (t*M))=∑ M,slopeChar h M at eq
  simp_rw [move] at eq
  rw [sum_neg_distrib] at eq
  change (∑ M,slopeChar h M)/(Fintype.card (Motion n):ℝ)=0
  rw [show (∑ M,slopeChar h M)=0 by linarith,zero_div]

private theorem fixed_target_of_unit {n : ℕ} [NeZero n] (M : Motion n) (unit : IsUnit (1-M.slope.val)) :
    ∃ x : ZMod n, M.apply true x=x := by
  obtain ⟨u,hu⟩ := unit
  let x := u.inv*M.target
  refine ⟨x,?_⟩
  have eq : (1-M.slope.val)*x=M.target := by rw [←hu]; simp [x,←mul_assoc]
  change M.target+M.slope.val*x=x
  linear_combination -eq

private theorem all_targets {l r : ℕ} [Fact l.Prime] (M : Motion (l^(r+1)))
    (ne : (unitAt (dvd_pow_self l (Nat.succ_ne_zero r)) M.slope).val≠1) :
    motionSurvival l (r+1) M=1 := by
  let h := dvd_pow_self l (Nat.succ_ne_zero r)
  let f := ZMod.castHom h (ZMod l)
  let c := 1-M.slope.val
  have nz : f c≠0 := by
    change f (1-M.slope.val)≠0
    rw [map_sub,map_one,sub_ne_zero];exact Ne.symm ne
  have valid : IsUnit c := by
    rw [←ZMod.natCast_zmod_val c]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : l.Prime) (Nat.succ_pos _)).mpr
    intro dv
    apply nz
    rw [←ZMod.natCast_zmod_val c,map_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dv
  obtain ⟨x,hx⟩ := fixed_target_of_unit M valid
  unfold motionSurvival survives
  apply if_neg
  rintro ⟨i,_,none⟩
  let k := level_dvd l i
  let g := ZMod.castHom k (ZMod (levelAt l i))
  have good : (M.reduce k).apply true (g x)=g x := (M.reduce_apply k true x).trans (congrArg g hx)
  have pos : 0<(M.reduce k).fixedCount true :=
    card_pos.mpr ⟨g x,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  change (M.reduce k).fixedCount true=0 at none
  omega

theorem weighted_survival {l : ℕ} [Fact l.Prime] (odd : Odd l) (r : ℕ) (A : PrimeAverage) :
    let h := dvd_pow_self l (Nat.succ_ne_zero r)
    uniform (Motion (l^(r+1))) (fun M => slopeChar h M*motionSurvival l (r+1) M)= -truncMass l (r+1) := by
  let h := dvd_pow_self l (Nat.succ_ne_zero r)
  have eq : (fun M => slopeChar h M*motionSurvival l (r+1) M) =
      slopeChar h + motionSurvival l (r+1) - (fun _ => 1) := by
    funext M
    change _=slopeChar h M+motionSurvival l (r+1) M-1
    by_cases id : (unitAt h M.slope).val=1
    · have one : slopeChar h M=1 := by simp [slopeChar,Layer.cycloChar,id]
      rw [one]; ring
    · rw [all_targets M id]; ring
  change uniform _ _=_
  rw [eq,map_sub,map_add,slope_char_zero odd h,motion_survival_mean A odd,uniform_one]
  ring

#print axioms slope_char_zero
#print axioms weighted_survival
end
end Arxiv.«2211.10788».OddHosoyaAction
