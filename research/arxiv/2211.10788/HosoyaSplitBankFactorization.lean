import HosoyaSplitBankLevels
import HosoyaDyadicAgreementMean
import HosoyaSplitFiniteFrobenius

/-! CRT factorization of split-slope agreement over all prime-power components. -/
namespace Arxiv.«2211.10788».SplitPrimeIndex
open Finset OddHosoyaAction OddHosoyaAction.QuadraticCRT AlmostPrimeSupport Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem parity_reduce {n d : ℕ} (h : d∣n) (k : 2∣d) (M : Motion n) :
    Motion.offsetParity k (M.reduce h)=Motion.offsetParity (k.trans h) M :=
  congrArg (fun T : Motion 2 => (T.source,T.target)) (Motion.reduce_trans h k M)

variable (s : Finset Nat.Primes) (r : ℕ)

def localWeight (j : Option s) : Motion (component s r j) → ℝ := match j with
  | none => dyadicScore r
  | some i => fun M => factor r i M*motionAgreement (primeAt i) (r+1) M

private theorem dyadic_gate_iff (M : Motion (bankLevel s r)) :
    bitGate r (M.reduce (component_div s r none)) ↔
      unitAt ((fourDiv r).trans (component_div s r none)) M.slope=1 ∧
      Motion.offsetParity ((by decide : 2∣4).trans ((fourDiv r).trans (component_div s r none))) M=0 := by
  simp only [bitGate,Motion.reduce_trans,gateFour,parity_reduce]
  rfl

theorem component_weights (h5 : five∈s) (h11 : eleven∈s) (M : Motion (bankLevel s r)) :
    let dv := divides_220 s r h5 h11
    let good := splitSlope ((by decide : 4∣220).trans dv) ((by decide : 5∣220).trans dv) ((by decide : 11∣220).trans dv)
    (∏ j : Option s,localWeight s r j (M.reduce (component_div s r j)))=
      4*(if good M.slope ∧ Motion.offsetParity ((by decide : 2∣220).trans dv) M=0 then
        dataWeight s r (fun j => (M.reduce (test_div s r j.1)).fixedCount j.2) else 0) := by
  intro dv good
  let h4 := (by decide : 4∣220).trans dv
  let H5 := (by decide : 5∣220).trans dv
  let H11 := (by decide : 11∣220).trans dv
  let h2 := (by decide : 2∣220).trans dv
  let D := M.reduce (component_div s r none)
  let W := motionAgreement 2 (r+2) D
  let V (i : s) := motionAgreement (primeAt i) (r+1) (M.reduce (component_div s r (some i)))
  let U := ∏ i : s,V i
  have factors := factor_product r h5 h11 (fun i => component_div s r (some i)) M
  rw [Fintype.prod_option]
  change dyadicScore r D * ∏ i : s,(factor r i (M.reduce (component_div s r (some i)))*V i)=_
  rw [prod_mul_distrib,factors,weight_motion]
  have gate : (good M.slope ∧ Motion.offsetParity h2 M=0) ↔
      bitGate r D ∧ Layer.cycloChar H5 M.slope=1 ∧ Layer.cycloChar H11 M.slope=1 := by
    rw [dyadic_gate_iff]
    unfold good splitSlope
    tauto
  simp only [gate]
  change (if bitGate r D then W else 0)*((1+slopeChar H5 M)*(1+slopeChar H11 M)*U)=
    4*(if bitGate r D ∧ Layer.cycloChar H5 M.slope=1 ∧ Layer.cycloChar H11 M.slope=1 then W*U else 0)
  have sign (p : ℕ) [Fact p.Prime] (h : p∣bankLevel s r) :
      Layer.cycloChar h M.slope=1 ∨ Layer.cycloChar h M.slope= -1 :=
    quadraticChar_dichotomy (unitAt h M.slope).ne_zero
  rcases sign 5 H5 with a|a <;> rcases sign 11 H11 with b|b <;> by_cases q : bitGate r D <;>
    simp [slopeChar,a,b,q]
  ring

theorem weight_product (A : Erdos478.RootMoments.PrimeAverage) (odds : ∀ i∈s,Odd i.val) :
    uniform (Motion (bankLevel s r)) (fun M => ∏ j : Option s, localWeight s r j (M.reduce (component_div s r j)))=
      ((1-2*truncMass 2 (r+1))/8)*∏ l∈s,localValue (fun q => 2*truncMass q (r+1)) l := by
  let : NeZero (∏ j : Option s,component s r j) := bank_ne s r
  have crt : uniform (Motion (bankLevel s r)) (fun M => ∏ j : Option s,localWeight s r j (M.reduce (component_div s r j)))=
      ∏ j : Option s,uniform (Motion (component s r j)) (localWeight s r j) :=
    Motion.coprime_product (component s r) (components_coprime s r odds) (localWeight s r)
  rw [crt,Fintype.prod_option]
  change uniform _ (dyadicScore r)*(∏ i : s, uniform (Motion (degree r i))
    (fun M => factor r i M*motionAgreement (primeAt i) (r+1) M))=_
  have row (i : s) := local_average r A i (odds i.val i.prop)
  simp_rw [row]
  rw [dyadic_mean,prod_coe_sort]

#print axioms component_weights
#print axioms weight_product
end
end Arxiv.«2211.10788».SplitPrimeIndex
