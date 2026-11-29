import Erdos722QuadraticLowerExponent
import Erdos722TwoSidedExponentBudget
import Erdos722QuadraticMatchingBudget

/-! The allowed relative lower error depends on the selected family size. -/
namespace Erdos722.BlockRefinements
open Finset Real Equiv
noncomputable section

def lowerError (q d a : ℕ) : ℝ := 32*sqrt ((a:ℝ)*d/q)

theorem lower_quarter {d a : ℕ} (ha : 1≤a) (hd : 3≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) {T : Finset (Finset (Fin ((4^d)^2+1)))}
    (target : T.IsBlockDesign 3 5) (W : Finset M.Word)
    (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤M.supportMean T-lowerError (4^d) d a*M.fullMean) :
    (W.card:ℝ)≤Fintype.card M.Word/(4*(2:ℝ)^(16*a*d*(4^d)^2)*((4^d)^2+1).factorial) := by
  let q := 4^d
  let n := 16*a*d*q^2
  let P := (4*d+1)*(q^2+1)
  let e := lowerError q d a
  let b := e^2*(M.fullMean/(4*M.momentRatio))
  have hq : 64≤q := Nat.pow_le_pow_right (by decide : 0<4) hd
  have qr : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have ep : 0≤e := by dsimp only [e,lowerError];positivity
  have eq : e^2*(q:ℝ)=1024*(a:ℝ)*d := by
    dsimp only [e,lowerError];rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have geom := mul_le_mul_of_nonneg_left (carrier_exponent hq M) (sq_nonneg e)
  have count : (M.master.card:ℝ)=(q:ℝ)*((q:ℝ)^2+1) := by exact_mod_cast quadratic_master_count (q:=q) (by omega) M
  rw [count] at geom
  have scale : 24*(a:ℝ)*d*(q:ℝ)^2≤b := by
    have ratio := congrArg (fun x : ℝ => x*((q:ℝ)^2+1)) eq
    have ap : 0≤(a:ℝ)*d := by positivity
    have aq : 0≤(a:ℝ)*d*(q:ℝ)^2 := by positivity
    change 24*(a:ℝ)*d*(q:ℝ)^2≤e^2*(M.fullMean/(4*M.momentRatio))
    linarith only [ratio,geom,ap,aq]
  have fee : 2+n+P≤24*a*d*q^2 := two_sided_lower_fee (by omega : 2≤q) (by omega) ha
  have realfee : ((2+n+P:ℕ):ℝ)≤b :=
    (Nat.cast_le.mpr fee).trans (by push_cast;exact scale)
  have ints : 4*2^n*(q^2+1).factorial≤2^(2+n+P) := by
    apply (Nat.mul_le_mul_left _ (square_perm_cost d)).trans
    change (4*2^n)*2^P≤2^(2+n+P)
    simp only [pow_add,show (2:ℕ)^2=4 by decide,le_refl]
  have powers (h : ℕ) : (2:ℝ)^h≤exp (h:ℝ) := by
    have bound : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    simpa only [←exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) bound h
  let cost := 4*(2:ℝ)^n*(q^2+1).factorial
  have pay : cost≤exp b := (show cost≤(2:ℝ)^(2+n+P) by dsimp only [cost];exact_mod_cast ints).trans
    ((powers _).trans (exp_le_exp.mpr realfee))
  have fresh : 0<(q+1-5-3).choose (5-3) := Nat.choose_pos (by omega)
  have km : 5≤q+1 := by omega
  have raw := M.full_lower_tail target km fresh ep W small
  have cp : 0<cost := by dsimp only [cost];positivity
  apply (le_div_iff₀ cp).mpr
  change (W.card:ℝ)*cost≤Fintype.card M.Word
  have bound : (W.card:ℝ)≤Fintype.card M.Word*exp (-b) := by simpa only [b,neg_mul] using raw
  calc _ ≤ (Fintype.card M.Word*exp (-b))*exp b := mul_le_mul bound pay cp.le (by positivity)
       _ = _ := by rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]

#print axioms lowerError
#print axioms lower_quarter
end
end Erdos722.BlockRefinements