import Green51LowerDimensionCounts
import Green51HyperplaneSecondaryBounds

/-! # Exponential tails for the effective denominator on dyadic dimension blocks -/

open scoped Pointwise

open Finset Green51UnevenAddresses Green51CircuitQuantization
open scoped Classical
namespace Green51CorrectionDistribution

noncomputable def lowDimensions (d : ℕ) (y : ℝ) :=
  (Ico (2^d) (2*(2^d))).filter (fun n => reduction n≤ y)

theorem low_iff {n T : ℕ} (hn : 32≤ n) (ht : T≤ n+1) :
    2*(n+1-T)*value n 1≤ 2^n ↔ reduction n≤ (T:ℝ)-1 := by
  have v : (0:ℝ)< value n 1 := by exact_mod_cast value_positive hn
  have pos : 0< (2:ℝ)*value n 1 := by positivity
  have nat : ((n+1-T:ℕ):ℝ)=n+1-T := by push_cast [Nat.cast_sub ht];rfl
  constructor
  · intro small
    have bound := high_reduction hn small
    linarith only [bound,nat]
  · intro lo
    have form : (n:ℝ)+1-T≤ (2:ℝ)^n/(2*value n 1) := by dsimp [reduction] at lo;linarith only [lo]
    have finite := (le_div_iff₀ pos).1 form
    have z : 2*((n+1-T:ℕ):ℝ)*value n 1≤ (2:ℝ)^n := by rw [nat];linarith only [finite]
    exact_mod_cast z

theorem rare_eq_low {d T : ℕ} (hd : 16≤ d) (ht : T≤ 2*d) :
    rare (2^d) T=lowDimensions d ((T:ℝ)-1) := by
  have cap := exponential_reserve hd
  ext n
  simp only [rare,lowDimensions,mem_filter,mem_Ico]
  apply and_congr_right
  intro hn
  exact low_iff (by omega) (by omega)

theorem dyadic_count {d T : ℕ} (hd : 16≤ d) (lo : d+4≤ T) (hi : T≤ 2*d) :
    2^(T-d-4)≤ (rare (2^d) T).card ∧ (rare (2^d) T).card≤ 360*2^(T-d) := by
  let j := T-d-4
  let s := T-2
  have ids : s=j+2+d := by dsimp [j,s];omega
  have bound : j+2≤ d := by dsimp [j];omega
  have size : 4*(2^j)≤ 2^d := by
    have v := Nat.pow_le_pow_right (n:=2) (by decide) bound
    rw [pow_add] at v
    norm_num at v
    omega
  have reserve := exponential_reserve hd
  have time : 4*s≤ 2^d := by dsimp [s];omega
  have q : 2^s=4*(2^j)*2^d := by rw [ids,pow_add,pow_add];ring
  have l := lower_count (X:=2^d) (P:=2^j) (s:=s) (by positivity) size time q
  rw [show s+2=T by dsimp [s];omega] at l
  have u := rare_upper (X:=2^d) (T:=T) (by omega)
  have e : 360*2^T=2^d*(360*2^(T-d)) := by
    calc
      360*2^T = 360*2^(d+(T-d)) := by rw [Nat.add_sub_of_le (show d≤ T by omega)]
      _ = _ := by rw [pow_add];ring
  rw [e] at u
  exact ⟨l,Nat.le_of_mul_le_mul_left u (by positivity)⟩

theorem deficit_tail {d r : ℕ} (hd : 16≤ d) (hr : r+4≤ d) :
    let N := (lowDimensions d (2*(d:ℝ)-r-1)).card
    (1:ℝ)/(16*2^r)≤ (N:ℝ)/2^d ∧ (N:ℝ)/2^d≤ 360/2^r := by
  let T := 2*d-r
  have lo : d+4≤ T := by dsimp [T];omega
  have hi : T≤ 2*d := by dsimp [T];omega
  have y : ((T:ℕ):ℝ)-1=2*(d:ℝ)-r-1 := by
    dsimp [T];push_cast [Nat.cast_sub (show r≤ 2*d by omega)];ring
  obtain ⟨ll,uu⟩ := dyadic_count hd lo hi
  rw [rare_eq_low hd hi,y] at ll uu
  let N := (lowDimensions d (2*(d:ℝ)-r-1)).card
  change 2^(T-d-4)≤ N at ll
  change N≤ 360*2^(T-d) at uu
  have left : 2^(T-d-4)*16*2^r=2^d := by
    rw [show (16:ℕ)=2^4 by decide,←pow_add,←pow_add,show T-d-4+4+r=d by dsimp [T];omega]
  have right : 2^(T-d)*2^r=2^d := by rw [←pow_add,show T-d+r=d by dsimp [T];omega]
  have a : 2^d≤ N*(16*2^r) := by
    rw [←left]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (16*2^r) ll
  have b : N*2^r≤ 360*2^d := by
    rw [←right]
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^r) uu
  change (1:ℝ)/(16*2^r)≤ (N:ℝ)/2^d ∧ (N:ℝ)/2^d≤ 360/2^r
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul]
    exact_mod_cast a
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    exact_mod_cast b

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.lowDimensions
#print axioms Green51CorrectionDistribution.low_iff
#print axioms Green51CorrectionDistribution.rare_eq_low
#print axioms Green51CorrectionDistribution.dyadic_count
#print axioms Green51CorrectionDistribution.deficit_tail
