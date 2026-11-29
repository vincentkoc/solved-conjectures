import Green51HyperplaneDeficitTails
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Bounded mean absolute error for the second-order term -/

open scoped Pointwise

open Finset Green51CircuitQuantization
open scoped Classical
namespace Green51CorrectionDistribution

noncomputable def belowCount (d n : ℕ) :=
  ((range (2*d+1)).filter (fun (T : ℕ) => reduction n≤ (T:ℝ)-1)).card

theorem error_count {d n : ℕ} (hd : 16≤ d) (hn : n∈Ico (2^d) (2*(2^d))) :
    |reduction n-2*(d:ℝ)|≤ 4+belowCount d n := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have r := exponential_reserve hd
  have eq : Nat.log 2 n=d := Nat.log_eq_of_pow_le_of_lt_pow lo (by rw [pow_succ];omega)
  have bound := outer_window (show 32≤ n by omega)
  rw [eq] at bound
  let x := 2*(d:ℝ)-reduction n
  by_cases neg : x< 0
  · rw [abs_of_nonneg (by dsimp [x] at neg;linarith)]
    linarith only [bound.2,(show (0:ℝ)≤belowCount d n by positivity)]
  · have pos : 0≤ x := le_of_not_gt neg
    let f := ⌊x⌋₊
    have fl : (f:ℝ)≤ x := Nat.floor_le pos
    have ceil : x< (f:ℝ)+1 := Nat.lt_floor_add_one x
    have d0 : 0≤ (d:ℝ) := Nat.cast_nonneg _
    have roomR : (f:ℝ)≤ 2*(d:ℝ)+1 := by dsimp [x] at fl;linarith only [fl,bound.1,d0]
    have room : f≤ 2*d+1 := by exact_mod_cast roomR
    have sub : Icc (2*d+1-f) (2*d)⊆(range (2*d+1)).filter (fun (T : ℕ) => reduction n≤ (T:ℝ)-1) := by
      intro T hT
      obtain ⟨l,u⟩ := mem_Icc.mp hT
      have add : 2*d+1≤ T+f := by omega
      have re : 2*(d:ℝ)+1≤ T+f := by exact_mod_cast add
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega),by dsimp [x] at fl;push_cast at re;linarith only [re,fl]⟩
    have card := card_le_card sub
    rw [Nat.card_Icc,show 2*d+1-(2*d+1-f)=f by omega] at card
    have natural : f≤belowCount d n := card
    have z : (f:ℝ)≤ belowCount d n := by exact_mod_cast natural
    rw [abs_of_nonpos (by dsimp [x] at pos;linarith)]
    dsimp [x] at ceil
    linarith only [ceil,z]

theorem total_below {d : ℕ} (hd : 16≤ d) :
    (∑ n ∈ Ico (2^d) (2*2^d),belowCount d n)≤ 720*2^d := by
  let X := 2^d
  let I := Ico X (2*X)
  let L := range (2*d+1)
  have trans : (∑ n ∈ I,belowCount d n)=(∑ T ∈ L,(lowDimensions d ((T:ℝ)-1 )).card) := by
    simpa only [I,L,X,belowCount,lowDimensions,bipartiteAbove,bipartiteBelow] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=I) (t:=L)
        (fun (n T : ℕ) => reduction n≤ (T:ℝ)-1))
  have u (T : ℕ) (ht : T∈L) : X*(lowDimensions d ((T:ℝ)-1)).card≤ 360*2^T := by
    have t : T≤ 2*d := by have := mem_range.mp ht;omega
    rw [←rare_eq_low hd t]
    apply rare_upper
    have m := exponential_reserve hd
    dsimp [X];omega
  have count := sum_le_sum u
  rw [←mul_sum,←mul_sum,←trans] at count
  have powers := powers_total (2*d)
  change (∑ t ∈ L,2^t)+1=2^(2*d+1) at powers
  rw [pow_succ,show 2*d=d+d by omega,pow_add] at powers
  have enough : X*(∑ n ∈ I,belowCount d n)≤ X*(720*X) := by
    change (∑ t ∈ L,2^t)+1=X*X*2 at powers
    nlinarith only [count,powers]
  exact Nat.le_of_mul_le_mul_left enough (by dsimp [X];positivity)

theorem dyadic_error {d : ℕ} (hd : 16≤ d) :
    (∑ n ∈ Ico (2^d) (2*2^d),|reduction n-2*(d:ℝ)|)≤ 724*(2:ℝ)^d := by
  let I := Ico (2^d) (2*2^d)
  have upper := sum_le_sum (s:=I) (fun n (hn : n∈I) => error_count hd hn)
  have cnt : I.card=2^d := by simp [I];omega
  have small : (∑ n ∈ I,(belowCount d n:ℝ))≤ 720*(2:ℝ)^d := by exact_mod_cast total_below hd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,cnt] at upper
  push_cast at upper
  linarith only [upper,small]

theorem dyadic_secondary {d : ℕ} (hd : 16≤ d) :
    (∑ n ∈ Ico (2^d) (2*2^d),|secondary n-2|)≤ 724*(2:ℝ)^d/d := by
  have pos : 0< (d:ℝ) := by exact_mod_cast (show 0< d by omega)
  let I := Ico (2^d) (2*2^d)
  have eq (n : ℕ) (hn : n∈I) : |secondary n-2|=|reduction n-2*(d:ℝ)|/d := by
    obtain ⟨low,high⟩ := mem_Ico.mp hn
    have logn : Nat.log 2 n=d := Nat.log_eq_of_pow_le_of_lt_pow low (by rw [pow_succ];omega)
    have step : reduction n/(d:ℝ)-2=(reduction n-2*d)/d := by field_simp
    rw [secondary,logn,step,abs_div,abs_of_pos pos]
  change (∑ n ∈ I,|secondary n-2|)≤_
  rw [sum_congr rfl eq,←sum_div]
  exact div_le_div_of_nonneg_right (dyadic_error hd) pos.le

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.belowCount
#print axioms Green51CorrectionDistribution.error_count
#print axioms Green51CorrectionDistribution.total_below
#print axioms Green51CorrectionDistribution.dyadic_error
#print axioms Green51CorrectionDistribution.dyadic_secondary
