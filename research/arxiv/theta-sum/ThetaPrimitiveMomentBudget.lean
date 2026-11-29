import ThetaPrimitiveOddCount
import ThetaPrimitiveCountProduct
import ThetaPointwiseOrders

/-! Divisor errors are negligible compared with the primitive odd count at every large odd modulus. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveMomentBudget
open Finset Real Filter ArithmeticFunction ThetaPrimitiveConductorCount ThetaPrimitiveMomentLower
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem divisor_budget : ∀ᶠ q : ℕ in atTop,256*(q.divisors.card:ℝ)^3*(1+log (q:ℝ))≤q := by
  obtain ⟨C,hC,H⟩ := ThetaPointwiseOrders.divisor_bound (by norm_num : (0:ℝ)<1/8)
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp top
  filter_upwards [top.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound (by norm_num : (0:ℝ)<1)),
    hr.eventually_ge_atTop (512*C^3+1),eventually_ge_atTop (1:ℕ)] with q hlog hh hq
  let x := (q:ℝ)^(1/8:ℝ)
  change 512*C^3+1≤x at hh
  have h₀ : 0≤(q:ℝ) := by positivity
  have hl : 0≤log (q:ℝ) := log_nonneg (by exact_mod_cast hq)
  have hx₀ : 0≤x := rpow_nonneg h₀ _
  have hx : 1≤x := by linarith only [hh,pow_pos hC 3]
  change ‖log (q:ℝ)‖≤1*‖x‖ at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hx₀] at hlog
  have h8 : x^8=(q:ℝ) := by dsimp [x];rw [←rpow_natCast,←rpow_mul h₀];norm_num
  have h4 : 512*C^3≤x^4 := by
    have he : x≤x^4 := by calc _ = x^1 := (pow_one _).symm
                               _ ≤ _ := pow_le_pow_right₀ hx (by norm_num)
    linarith
  calc _ ≤ 256*(C*x)^3*(2*x) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (H q hq) 3) (by norm_num))
              (by linarith only [hx,hlog]) (by linarith only [hl]) (by positivity)
       _ = (512*C^3)*x^4 := by ring
       _ ≤ x^4*x^4 := mul_le_mul_of_nonneg_right h4 (by positivity)
       _ = _ := by rw [←pow_add];exact h8

theorem totient_budget {q : ℕ} (hq : 0<q) : q≤q.divisors.card*q.totient := by
  calc q = ∑ d∈q.divisors,d.totient := (Nat.sum_totient q).symm
       _ ≤ ∑ _d∈q.divisors,q.totient := sum_le_sum (fun d hd => Nat.le_of_dvd
         (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
       _ = _ := by simp

theorem relative : ∀ᶠ q : ℕ in atTop,Odd q →
    2*(1+2*(1+2*log (q:ℝ))*q.divisors.card)≤((good q).card:ℝ) ∧
    (q.totient:ℝ)^2≤8*q*((good q).card:ℝ) := by
  filter_upwards [divisor_budget,eventually_ge_atTop (2:ℕ)] with q hbud hq
  intro ho
  let : NeZero q := ⟨by omega⟩
  let D : ℝ := q.divisors.card
  let G : ℝ := (good q).card
  let L := log (q:ℝ)
  have hp : 0<(q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : 1≤D := by
    dsimp [D];exact_mod_cast (show 1≤q.divisors.card from card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩)
  have hL : 0≤L := log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have ht : (q:ℝ)≤D*q.totient := by dsimp [D];exact_mod_cast totient_budget ho.pos
  have hμ : ((μ q:ℤ):ℝ)≤1 := by exact_mod_cast (le_abs_self _).trans (abs_moebius_le_one (n:=q))
  have he := ThetaPrimitiveOddCount.exact_count ho
  change 2*G=prim q-_ at he
  have hc := ThetaPrimitiveCountProduct.all_odd ho
  have hf : (q.totient:ℝ)^2≤2*q*(2*G+1) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left (show prim q≤2*G+1 by linarith) hp.le]
  have hpre : (q:ℝ)≤2*D^2*(2*G+1) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [pow_le_pow_left₀ hp.le ht 2,mul_le_mul_of_nonneg_left hf (sq_nonneg D)]
  change 256*D^3*(1+L)≤q at hbud
  have hE : 2*(1+2*(1+2*L)*D)≤G := by
    by_contra! hh
    have h₁ : D^2≤D^3 := by nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg D)]
    have h₂ : 0≤D^3*L := mul_nonneg (pow_nonneg (by linarith) _) hL
    have h₃ : 0<D^3 := pow_pos (by linarith) _
    nlinarith only [hpre,hbud,mul_lt_mul_of_pos_left hh (show 0<D^2 by positivity),h₁,h₂,h₃]
  refine ⟨hE,?_⟩
  change _≤8*(q:ℝ)*G
  have hg : 1≤G := by nlinarith only [hE,hD,mul_nonneg hL (show 0≤D by linarith)]
  nlinarith only [hf,mul_le_mul_of_nonneg_left hg hp.le]

#print axioms divisor_budget
#print axioms relative
end
end Arxiv.«2501.03234».ThetaPrimitiveMomentBudget
