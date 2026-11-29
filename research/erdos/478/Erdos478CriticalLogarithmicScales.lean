import Erdos478MaximalDyadicFactorialCost

/-! # The critical two-fifths factorial scale after division by the prime logarithm -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients
open scoped Classical
noncomputable section

def logScale (p : ℕ) := (p:ℝ)/log p
def denom (y : ℝ) (k : ℕ) := ⌊y^(1/10:ℝ)/(2:ℝ)^k⌋₊
def length (y : ℝ) := ⌊y^(1/5:ℝ)⌋₊
def limits (k p : ℕ) := denom (logScale p) k
def span (p : ℕ) := length (logScale p)

theorem high_scale {X p : ℕ} (logX : 2≤log (X:ℝ)) (le : p≤X) (big : sqrt (X:ℝ)≤p) :
    logScale p≤2*logScale X := by
  have x0 : 0≤(X:ℝ) := by positivity
  have xp : (0:ℝ)<X := by by_contra! h;rw [show (X:ℝ)=0 by linarith,log_zero] at logX;linarith
  have lp := log_le_log (sqrt_pos.mpr xp) big
  rw [log_sqrt x0] at lp
  have pp : 0<log (p:ℝ) := by linarith
  have xlog : 0<log (X:ℝ) := by linarith
  unfold logScale
  rw [←mul_div_assoc,div_le_div_iff₀ pp xlog]
  have mul := mul_le_mul_of_nonneg_left (show log (X:ℝ)≤2*log (p:ℝ) by linarith) x0
  have lef := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le : (p:ℝ)≤X) xlog.le
  linarith only [mul,lef]

theorem cap_scales {X p : ℕ} (logX : 2≤log (X:ℝ)) (prime : p.Prime) (le : p≤X)
    (big : sqrt (X:ℝ)≤p) :
    span p≤length (2*logScale X) ∧ ∀ k,limits k p≤denom (2*logScale X) k := by
  have nn : 0≤logScale p := div_nonneg (Nat.cast_nonneg _) (log_nonneg (Nat.one_le_cast.mpr prime.one_le))
  have h := high_scale logX le big
  exact ⟨Nat.floor_le_floor (rpow_le_rpow nn h (by norm_num)),fun k =>
    Nat.floor_le_floor (div_le_div_of_nonneg_right (rpow_le_rpow nn h (by norm_num)) (by positivity))⟩

theorem clip_cost {X : ℕ} (large : 2≤X) (logX : 2≤log (X:ℝ)) (k : ℕ)
    (qp : 0<denom (2*logScale X) k) (hp : 0<length (2*logScale X)) :
    (8:ℝ)^k*spanCost (denom (2*logScale X) k) (length (2*logScale X))≤144*X*(1/2:ℝ)^k := by
  let y := 2*logScale X
  let q := denom y k
  let h := length y
  have xp : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have xl : 0<log (X:ℝ) := by linarith
  have norm : y*log X=2*X := by dsimp [y,logScale];field_simp
  have yy : 1≤y := by
    dsimp [y,logScale]
    rw [←mul_div_assoc,le_div_iff₀ xl,one_mul]
    linarith [log_le_sub_one_of_pos xp]
  have yx : y≤X := by nlinarith [mul_le_mul_of_nonneg_right logX (show 0≤y by linarith)]
  have qraw : (q:ℝ)≤y^(1/10:ℝ)/(2:ℝ)^k := Nat.floor_le (by positivity)
  have hraw : (h:ℝ)≤y^(1/5:ℝ) := Nat.floor_le (by positivity)
  have qx : (q:ℝ)≤X := qraw.trans ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
    (((rpow_le_rpow_of_exponent_le yy (by norm_num : (1/10:ℝ)≤1)).trans_eq (rpow_one y)).trans yx))
  have hx : (h:ℝ)≤X := hraw.trans (((rpow_le_rpow_of_exponent_le yy (by norm_num : (1/5:ℝ)≤1)).trans_eq (rpow_one y)).trans yx)
  have l : log (2*(q:ℝ)*h)≤3*log X := by
    calc _≤log ((X:ℝ)*X*X) := by
           apply log_le_log (by positivity)
           gcongr
           exact_mod_cast large
         _=_ := by rw [log_mul (mul_ne_zero xp.ne' xp.ne') xp.ne',log_mul xp.ne' xp.ne'];ring
  have nonneg : 0≤log (2*(q:ℝ)*h) := by
    have u : (1:ℝ)≤q := by exact_mod_cast qp
    have v : (1:ℝ)≤h := by exact_mod_cast hp
    exact log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le u v])
  have yy0 := (zero_lt_one.trans_le yy).le
  have powers : (y^(1/10:ℝ))^4*(y^(1/5:ℝ))^3=y := by
    rw [←rpow_mul_natCast yy0,←rpow_mul_natCast yy0,←rpow_add (by linarith)]
    norm_num
  have geo : (8:ℝ)^k/((2:ℝ)^k)^4=(1/2:ℝ)^k := by rw [←pow_mul,(Nat.mul_comm k 4),pow_mul,←div_pow];norm_num
  change _*(24*(q:ℝ)^4*h^3*log (2*(q:ℝ)*h))≤_
  calc _≤(8:ℝ)^k*(24*(y^(1/10:ℝ)/(2:ℝ)^k)^4*(y^(1/5:ℝ))^3*(3*log X)) := by gcongr
       _=72*((8:ℝ)^k/((2:ℝ)^k)^4)*((y^(1/10:ℝ))^4*(y^(1/5:ℝ))^3)*(log X) := by ring
       _=_ := by rw [powers,geo];nlinarith only [congrArg (fun a : ℝ => 72*(1/2:ℝ)^k*a) norm]

#print axioms high_scale
#print axioms clip_cost
end
end Erdos478.LogFarey
