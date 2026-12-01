import HosoyaQuadraticOffsetBits

/-! Every slope fibre contains one of the four offset parity classes.
Removing its two parity defects identifies the full affine set with
four copies of the Galois image. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478 Erdos478.FrobeniusCounts Finset
open scoped Classical
noncomputable section

abbrev Bits := ZMod 2 × ZMod 2
def liftBits (n : ℕ) (b : Bits) : ZMod n × ZMod n := (b.1.val,b.2.val)
def translate {n : ℕ} (x : ZMod n × ZMod n) (M : Motion n) : Motion n :=
  ⟨M.slope,M.source+x.1,M.target+x.2⟩

theorem parity_translate {n : ℕ} (h : 2∣n) (M : Motion n) (b : Bits) :
    Motion.offsetParity h (translate (liftBits n b) M)=Motion.offsetParity h M+b := by
  apply Prod.ext <;> simp only [Motion.offsetParity,translate,liftBits,map_add,map_natCast,
    ZMod.natCast_zmod_val,Prod.fst_add,Prod.snd_add]

theorem shift_cancel {n : ℕ} (x : ZMod n × ZMod n) (M : Motion n) :
    translate x (translate (-x) M)=M ∧ translate (-x) (translate x M)=M := by
  constructor <;> apply Motion.ext <;> simp [translate]

variable {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]
variable {m : ℕ} [NeZero (2*m)] (L : Layer K (2*m)) (level : 220∣2*m)

include level in
theorem four_cosets : Function.Bijective (fun v : L.action.range × Bits =>
    translate (liftBits (2*m) v.2) v.1.val) := by
  let two := dvd_mul_right 2 m
  constructor
  · rintro ⟨⟨M,hm⟩,b⟩ ⟨⟨N,hn⟩,c⟩ eq
    change translate (liftBits (2*m) b) M=translate (liftBits (2*m) c) N at eq
    have sl := congrArg (fun U : Motion (2*m) => U.slope) eq
    change M.slope=N.slope at sl
    have par := (L.same_slope_mem level hn sl).mp hm
    have e := congrArg (Motion.offsetParity two) eq
    rw [parity_translate,parity_translate,par] at e
    have same := add_left_cancel e
    subst c
    have undo := congrArg (translate (-liftBits (2*m) b)) eq
    rw [(shift_cancel _ _).2,(shift_cancel _ _).2] at undo
    subst N;rfl
  · intro M
    obtain ⟨g,hg⟩ := L.all_slopes M.slope
    let b := Motion.offsetParity two M-Motion.offsetParity two (L.action g)
    let N := translate (-liftBits (2*m) b) M
    have eq : translate (liftBits (2*m) b) N=M := (shift_cancel _ _).1
    have h := congrArg (Motion.offsetParity two) eq
    rw [parity_translate] at h
    have diff : Motion.offsetParity two N=Motion.offsetParity two (L.action g) := by
      calc
        _ = (Motion.offsetParity two N+b)-b := (add_sub_cancel_right ..).symm
        _ = Motion.offsetParity two M-b := congrArg (·-b) h
        _ = _ := by dsimp [b];abel
    have mem := (L.same_slope_mem level (show L.action g∈L.action.range from ⟨g,rfl⟩)
      (show N.slope=(L.action g).slope from hg.symm)).mpr diff
    exact ⟨(⟨N,mem⟩,b),eq⟩

include level in
theorem image_mean (w : Motion (2*m) → ℝ) :
    uniform (Aut K) (fun g => w (L.action g))=
      4*uniform (Motion (2*m)) (fun M => if M∈L.action.range then w M else 0) := by
  let R := L.action.range
  let I (M : Motion (2*m)) : ℝ := if M∈R then w M else 0
  have eq := Fintype.sum_subtype_add_sum_subtype (fun M => M∈R) I
  have total : ∑ M,I M=∑ M : R,w M.val := by
    have yes (x : R) : I x.val=w x.val := if_pos x.property
    have no (x : {M : Motion (2*m) // M∉R}) : I x.val=0 := if_neg x.property
    rw [←eq];simp only [yes,no,sum_const_zero,add_zero]
    congr 1;ext x;simp
  have card := Fintype.card_congr (Equiv.ofBijective _ (four_cosets L level))
  have four : Fintype.card (Motion (2*m))=Fintype.card R*4 := by
    simpa only [Fintype.card_prod,ZMod.card,show 2*2=4 by decide] using card.symm
  apply (LowGapAction.quotient_mean L.action.rangeRestrict L.action.rangeRestrict_surjective (fun M : R => w M.val)).trans
  change (∑ M : R,w M.val)/(Fintype.card R:ℝ)=4*((∑ M,I M)/(Fintype.card (Motion (2*m)):ℝ))
  rw [total,four,Nat.cast_mul,Nat.cast_ofNat];ring

#print axioms four_cosets
#print axioms image_mean
end
end Arxiv.«2211.10788».NormEuler
