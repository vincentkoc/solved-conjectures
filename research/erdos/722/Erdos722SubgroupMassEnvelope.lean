import Erdos722NormalizedSubgroupCounts
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Summable bounds on all normalized subgroup strata -/

namespace Erdos722.SlopeLimit
open Real Filter Topology
noncomputable section

theorem powTwo_mono : Monotone powTwo := by
  intro a b h
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num)))

theorem powTwo_neg_mul_nat (x : ℝ) (n : ℕ) :
    powTwo (-(x*n))=(powTwo (-x))^n := by
  induction n with
  | zero => simp [powTwo]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,neg_add,powTwo_add,ih,pow_succ]

def decay := powTwo (-(1/4:ℝ))

theorem decay_bounds : 0<decay ∧ decay<1 := by
  refine ⟨powTwo_pos _,?_⟩
  change exp _<1
  apply exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (by norm_num) (log_pos (by norm_num))

def envelope (z : Parts) : ℝ :=
  4096*(decay^z.1*(decay^z.2.1*(decay^z.2.2.1*(decay^z.2.2.2.1*decay^z.2.2.2.2))))

theorem envelope_summable : Summable envelope := by
  have base := summable_geometric_of_lt_one decay_bounds.1.le decay_bounds.2
  have pos : 0≤fun n : ℕ => decay^n := fun _ => pow_nonneg decay_bounds.1.le _
  have two := base.mul_of_nonneg base pos pos
  have pos2 : 0≤fun x : ℕ×ℕ => decay^x.1*decay^x.2 := fun _ => mul_nonneg (pos _) (pos _)
  have three := base.mul_of_nonneg two pos pos2
  have pos3 : 0≤fun x : ℕ×ℕ×ℕ => decay^x.1*(decay^x.2.1*decay^x.2.2) := fun _ => mul_nonneg (pos _) (pos2 _)
  have four := base.mul_of_nonneg three pos pos3
  have pos4 : 0≤fun x : ℕ×ℕ×ℕ×ℕ => decay^x.1*(decay^x.2.1*(decay^x.2.2.1*decay^x.2.2.2)) :=
    fun _ => mul_nonneg (pos _) (pos3 _)
  exact (base.mul_of_nonneg four pos pos4).mul_left 4096

theorem weight_upper (d : ℕ) (k t u v w : ℕ) :
    weight d (k,t,u,v,w)≤4096*powTwo (-loss d k t u v w) := by
  classical
  by_cases ok : fits d (k,t,u,v,w)
  · rw [weight_formula d k t u v w ok]
    let h := relationDim d (k,t,u,v,w)
    have lo (i : ℕ) : (1/4:ℝ)≤phi i := phi_lower i
    have lo' := mul_le_mul_of_nonneg_left (phi_bounds d).2 (powTwo_pos (-loss d k t u v w)).le
    have pk := (phi_bounds k).1
    have pt := (phi_bounds t).1
    have pu := (phi_bounds u).1
    have pv := (phi_bounds v).1
    have pw := (phi_bounds w).1
    have ph := (phi_bounds h).1
    have prod : (1/4:ℝ)^6≤phi k*phi t*phi u*phi v*phi w*phi h := by
      rw [show (1/4:ℝ)^6=1/4*(1/4)*(1/4)*(1/4)*(1/4)*(1/4) by norm_num]
      gcongr <;> first | positivity | exact lo _
    apply (div_le_iff₀ (by change 0<phi k*phi t*phi u*phi v*phi w*phi h; positivity)).2
    change _≤_* (phi k*phi t*phi u*phi v*phi w*phi h)
    nlinarith [mul_le_mul_of_nonneg_left prod (powTwo_pos (-loss d k t u v w)).le]
  · rw [weight,if_neg ok]
    exact mul_nonneg (by norm_num) (powTwo_pos _).le

theorem weight_envelope {d : ℕ} (hd : 1≤d) (z : Parts) : weight d z≤envelope z := by
  obtain ⟨k,t,u,v,w⟩ := z
  have sq (n : ℕ) : (n:ℝ)≤(n:ℝ)^2 := by
    cases n with
    | zero => norm_num
    | succ n =>
      push_cast
      nlinarith [sq_nonneg (n:ℝ)]
  have dim : (1:ℝ)≤d := by exact_mod_cast hd
  have axis := axisLoss_ge (u:ℝ) v w
  have small : ((1/4:ℝ)*((k+t+u+v+w:ℕ):ℝ))≤loss d k t u v w := by
    unfold loss
    push_cast
    nlinarith [sq u,sq v,sq w,sq_nonneg ((k:ℝ)-t),
      mul_nonneg (sub_nonneg.mpr dim) (show 0≤(k:ℝ)+t by positivity)]
  apply (weight_upper d k t u v w).trans
  change _ ≤ 4096 * (decay^k*(decay^t*(decay^u*(decay^v*decay^w))))
  rw [←pow_add,←pow_add,←pow_add,←pow_add,show k+(t+(u+(v+w)))=k+t+u+v+w by omega]
  exact mul_le_mul_of_nonneg_left ((powTwo_mono (neg_le_neg small)).trans_eq (powTwo_neg_mul_nat _ _)) (by norm_num)

#print axioms weight_envelope

#print axioms envelope_summable
end
end Erdos722.SlopeLimit