import Erdos722QuadraticCenteredDeviation
import Erdos722UpperPackingQuarter
import Erdos722TwoSidedExponentBudget

/-! Selecting a family while retaining the logarithmically calibrated lower error. -/
namespace Erdos722.BlockRefinements
open Finset Real Equiv Erdos722.RefinementPacking
noncomputable section

theorem centered_quarter {d a : ℕ} (ha : 1≤a) (hd : 3≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) {T : Finset (Finset (Fin ((4^d)^2+1)))}
    (target : uniqueThrough 3 T) (W : Finset M.Word)
    (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤M.supportMean T-centeredError (4^d) d a*M.fullMean) :
    (W.card:ℝ)≤Fintype.card M.Word/(4*(2:ℝ)^(16*a*d*(4^d)^2)*((4^d)^2+1).factorial) := by
  let q := 4^d
  let n := 16*a*d*q^2
  let P := (4*d+1)*(q^2+1)
  let b := 24*(a:ℝ)*d*(q:ℝ)^2
  have hq : 64≤q := Nat.pow_le_pow_right (by decide : 0<4) hd
  have fee : 2+n+P≤24*a*d*q^2 := two_sided_lower_fee (by omega : 2≤q) (by omega) ha
  have realfee : ((2+n+P:ℕ):ℝ)≤b := by dsimp only [b];exact_mod_cast fee
  have pay : (4*(2:ℝ)^n*(q^2+1).factorial)≤exp b := by
    have ints := Nat.mul_le_mul_left (4*2^n) (square_perm_cost d)
    have total : 4*2^n*(q^2+1).factorial≤2^(2+n+P) := ints.trans_eq (by
      change 4*2^n*2^P=2^(2+n+P)
      simp only [pow_add,show (2:ℕ)^2=4 by decide])
    have re : (4*(2:ℝ)^n*(q^2+1).factorial)≤(2:ℝ)^(2+n+P) := by exact_mod_cast total
    have base : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have powers := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) base (2+n+P)
    rw [←exp_nat_mul,mul_one] at powers
    exact re.trans (powers.trans (exp_le_exp.mpr realfee))
  have raw := quadratic_centered_tail hq (by omega) ha M target W small
  change (W.card:ℝ)≤Fintype.card M.Word*exp (-b) at raw
  apply (le_div_iff₀ (by positivity)).mpr
  calc _ ≤ (Fintype.card M.Word*exp (-b))*exp b :=
          mul_le_mul raw pay (by positivity) (by positivity)
       _ = _ := by rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]

theorem centered_quadratic_family (d k a : ℕ) (ha : 1≤a) (ak : a≤k) (fit : 16*2^k≤d)
    (M : Model (Fin ((4^d)^2+1)) 3 5 (4^d+1)) :
    ∃ F,M.Separated (tiltedOverlap d k a) F ∧ M.LowerSupported (centeredError (4^d) d a*M.fullMean) F ∧
      2^(16*a*d*(4^d)^2)≤F.card := by
  let q := 4^d
  let Q : ℝ := (2:ℝ)^(16*a*d*q^2)
  let N : ℝ := Fintype.card M.Word
  let P : ℝ := (q^2+1).factorial
  have pk : 0<2^k := pow_pos (by decide) _
  have d5 : 5≤d := by omega
  have posQ : 0<Q := by dsimp only [Q];positivity
  have posP : 0<P := by dsimp only [P];positivity
  have posN : 0<N := by dsimp only [N];exact_mod_cast Fintype.card_pos
  have theta := tiltedOverlap_le_one d5 (ha.trans ak) ak
  have low (w : M.Word) (g : Perm (Fin (q^2+1))) (W : Finset M.Word)
      (small : ∀ u∈W,((M.blocks u∩relabel g (M.blocks w)).card:ℝ)≤M.supportMean (relabel g (M.blocks w))-
            centeredError q d a*M.fullMean) : (W.card:ℝ)≤N/(4*Q*P) :=
    centered_quarter ha (by omega) M (design_uniqueThrough (relabel_design (M.ordinary w) g)) W small
  obtain ⟨F,upper,lower,count⟩ := M.two_sided_family theta (upper_quarter ha ak fit M) low
  change N≤(F.card:ℝ)*(2*(N/(4*Q)+(Fintype.card (Fin (q^2+1))).factorial*(N/(4*Q*P)))) at count
  rw [Fintype.card_fin] at count
  change N≤(F.card:ℝ)*(2*(N/(4*Q)+P*(N/(4*Q*P)))) at count
  have value : 2*(N/(4*Q)+P*(N/(4*Q*P)))=N/Q := by field_simp;ring
  rw [value,←mul_div_assoc,le_div_iff₀ posQ] at count
  have many : Q≤F.card := le_of_mul_le_mul_right (by linarith only [count] : Q*N≤(F.card:ℝ)*N) posN
  refine ⟨F,upper,lower,?_⟩
  dsimp only [Q,q] at many
  exact_mod_cast many

#print axioms centered_quarter
#print axioms centered_quadratic_family
end
end Erdos722.BlockRefinements
