import HosoyaNormDyadicRootTests
import HosoyaNormOddCharacterSectors

/-! The parity restriction on the Galois image becomes a dyadic
indicator once the two odd quadratic characters are prescribed. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def plus {q n : ℕ} [Fact q.Prime] (d : q∣n) (M : Motion n) : Bool :=
  decide (Layer.cycloChar d M.slope=1)

theorem sign_value {q n : ℕ} [Fact q.Prime] (d : q∣n) (M : Motion n) :
    Layer.cycloChar d M.slope=chooseSign (plus d M) := by
  have h := quadraticChar_dichotomy (unitAt d M.slope).ne_zero
  change Layer.cycloChar d M.slope=1 ∨ Layer.cycloChar d M.slope= -1 at h
  rcases h with a|a <;> simp [plus,chooseSign,a]

theorem char_reduce {q k n : ℕ} [Fact q.Prime] (d : q∣k) (h : k∣n) (M : Motion n) :
    Layer.cycloChar d (M.reduce h).slope=Layer.cycloChar (d.trans h) M.slope := by
  have eq := congrArg Motion.slope (Motion.reduce_trans h d M)
  exact congrArg (fun u : (ZMod q)ˣ => quadraticChar (ZMod q) u.val) eq

def rowPass {n : ℕ} (a b : Bool) (M : Motion n) : Prop :=
  let row := decide (M.slope.val.val ≡ 1 [MOD 4])
  (2∣M.source.val ↔ matchBit row a=true) ∧ (2∣M.target.val ↔ matchBit row b=true)

theorem gate_indicator {n : ℕ} (a b : Bool) (M : Motion n) :
    gate a b M=if rowPass a b M then 1 else 0 := by
  by_cases sl : M.slope.val.val ≡ 1 [MOD 4] <;> by_cases x : 2∣M.source.val <;> by_cases y : 2∣M.target.val <;>
    cases a <;> cases b <;> norm_num [gate,line,slopeRow,axis,matchBit,part,dividesAxis,identityAxis,
      rowPass,U,D,sl,x,y]

theorem bit_reduction {n k : ℕ} [NeZero k] (h : k∣n) (two : 2∣k) (M : Motion n) (b : Bool) :
    bit (two.trans h) M b=0 ↔ 2∣(if b then (M.reduce h).target else (M.reduce h).source).val := by
  rw [bit,←Motion.reduce_trans h two]
  cases b
  · simpa only [Motion.apply,mul_zero,add_zero,Bool.false_eq_true,if_false,Motion.reduce] using reduced_zero two (M.reduce h).source
  · simpa only [Motion.apply,mul_zero,add_zero,if_true,Motion.reduce] using reduced_zero two (M.reduce h).target

theorem gate_image {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]
    {m k : ℕ} [NeZero (2*m)] [NeZero k] (L : Layer K (2*m)) (level : 220∣2*m)
    (h : k∣2*m) (four : 4∣k) (M : Motion (2*m)) (a b : Bool)
    (ha : Layer.cycloChar ((by decide : 5∣220).trans level) M.slope=chooseSign a)
    (hb : Layer.cycloChar ((by decide : 11∣220).trans level) M.slope=chooseSign b) :
    gate a b (M.reduce h)=if M∈L.action.range then 1 else 0 := by
  rw [gate_indicator]
  apply if_congr _ rfl rfl
  rw [image_iff L level]
  let low := M.reduce h
  let fourN := four.trans h
  have qu : unitAt fourN M.slope=1 ↔ low.slope.val.val ≡ 1 [MOD 4] := by
    rw [←reduced_slope four low]
    change (M.reduce fourN).slope=1 ↔ ((M.reduce h).reduce four).slope=1
    rw [Motion.reduce_trans]
  have proj (c : Bool) := bit_reduction h ((by decide : 2∣4).trans four) M c
  simp only [Bool.forall_bool,proj,componentSign,ha,hb,Bool.false_eq_true,if_false,if_true,quarticSign]
  change rowPass a b low ↔ _
  by_cases q : unitAt fourN M.slope=1
  · have eq := qu.mp q
    cases a <;> cases b <;> simp [rowPass,chooseSign,matchBit,eq,q,low]
  · have eq := mt qu.mpr q
    cases a <;> cases b <;> simp [rowPass,chooseSign,matchBit,eq,q,low]

#print axioms gate_image
#print axioms char_reduce
end
end Arxiv.«2211.10788».NormEuler
