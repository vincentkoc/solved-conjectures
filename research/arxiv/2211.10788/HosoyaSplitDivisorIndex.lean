import HosoyaSplitPrimeIndices
import HosoyaDicksonTracePeriod

/-! A prime divisor of a Hosoya diagonal passes every split conductor test. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity.Logs
open QuinticTests DicksonDivisors PrimaryObstructions
noncomputable section

variable {p : ℕ} [Fact p.Prime] (L : Logs p)

private theorem trace_coordinate (large : 11<p) (b : Bool) :
    traceValue (torusValue L.s b)=level b := by
  have unit {a : ℕ} (ha : 0<a) (h : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha h ((ZMod.natCast_eq_zero_iff ..).mp e)
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast unit (a:=2) (by decide) (by omega)
  have h11 : (11:ZMod p)≠0 := by exact_mod_cast unit (a:=11) (by decide) large
  have h22 : (22:ZMod p)≠0 := by simpa only [show (22:ZMod p)=2*11 by norm_num] using mul_ne_zero h2 h11
  have hp : torusValue L.s b*torusValue (-L.s) b=1 := by
    cases b <;> simp only [torusValue,Bool.false_eq_true,if_true,if_false] <;>
      field_simp <;> ring_nf <;> rw [L.sq] <;> norm_num
  rw [traceValue,←eq_inv_of_mul_eq_one_right hp]
  cases b <;> simp only [torusValue,level,Bool.false_eq_true,if_true,if_false] <;> field_simp <;> ring

theorem divisor_index (large : 11<p) (hit : ∃ n, p∣lucasFibonacciSum n) :
    (p-1).gcd L.a ∣ (p-1).gcd L.b := by
  obtain ⟨n,dv⟩ := hit
  have h11 : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have hz := congrArg (Int.castRingHom (ZMod p)) (upper_trace_multiple n)
  simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,Int.coe_castRingHom,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff ..).mpr dv,mul_zero,zero_mul] at hz
  have tr : D n (-3:ZMod p)=27/11 := (eq_div_iff h11).mpr (by linear_combination hz)
  let x : ZMod p := (L.g:ZMod p)^L.a
  let y : ZMod p := (L.g:ZMod p)^L.b
  have nx : x≠0 := pow_ne_zero _ L.g.ne_zero
  have ny : y≠0 := pow_ne_zero _ L.g.ne_zero
  have tx : traceValue x=(-3:ZMod p) := by simpa only [x,L.src,level,Bool.false_eq_true,if_false] using L.trace_coordinate large false
  have ty : traceValue y=(27/11:ZMod p) := by simpa only [y,L.tgt,level,if_true] using L.trace_coordinate large true
  have trace : traceValue (x^n)=traceValue y := by rw [←eval_trace nx n,tx,ty]; exact tr
  have d := Nat.gcd_dvd_left (p-1) L.a
  have an : (p-1).gcd L.a∣L.a*n := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  apply Nat.dvd_gcd d
  rcases (trace_eq (pow_ne_zero n nx) ny).mp trace with h|h
  · have powers : L.g^(L.a*n)=L.g^L.b := Units.ext (by simpa only [Units.val_pow_eq_pow_val,pow_mul] using h)
    have eq := pow_eq_pow_iff_modEq.mp powers
    rw [←orderOf_units,L.order] at eq
    exact (eq.dvd_iff d).mp an
  · have one : L.g^(L.a*n+L.b)=1 := by
      apply Units.ext
      change (L.g:ZMod p)^(L.a*n+L.b)=1
      rw [pow_add,pow_mul]
      change x^n*y=1
      rw [h,inv_mul_cancel₀ ny]
    have e := orderOf_dvd_of_pow_eq_one one
    rw [←orderOf_units,L.order] at e
    exact (Nat.dvd_add_iff_right an).mpr (dvd_trans d e)

#print axioms divisor_index
end
end Arxiv.«2211.10788».HosoyaSplitDensity.Logs
