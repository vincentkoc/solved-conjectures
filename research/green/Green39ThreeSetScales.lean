import Green39TripleEntropy
import Green39FewImages

/-! # Scales for the three-set covering bound -/

open Real Filter Topology Green39TripleEntropy

namespace Green39ThreeSetScales

noncomputable def root (z : ℝ) : ℝ := exp (z/96)
noncomputable def branch (t : ℝ) : ℕ := ⌈t^12⌉₊
noncomputable def halfLevel (t : ℝ) : ℕ := ⌈t^24⌉₊
noncomputable def probes (t : ℝ) : ℕ := ⌈t^32⌉₊

theorem absorb {t c : ℝ} (one : 1≤t) (cost : c≤t) {a b : ℕ} (gap : a<b) :
    c*t^a ≤ t^b := by
  calc
    _ ≤ t*t^a := mul_le_mul_of_nonneg_right cost (pow_nonneg (zero_le_one.trans one) _)
    _ = t^(a+1) := by rw [pow_succ,mul_comm]
    _ ≤ t^b := pow_le_pow_right₀ one gap

theorem rounded {t : ℝ} (one : 1≤t) (a : ℕ) :
    t^a ≤ ⌈t^a⌉₊ ∧ (⌈t^a⌉₊:ℕ) ≤ (2*t^a:ℝ) := by
  have base := one_le_pow₀ one (n:=a)
  have upper := Nat.ceil_lt_add_one (zero_le_one.trans base)
  exact ⟨Nat.le_ceil _,by linarith⟩

theorem eventual_size :
    ∀ᶠ k : ℕ in atTop,1≤log (k:ℝ) ∧ 1000000≤root (log k) ∧
      log k ≤ root (log k) ∧ (3*log k)^24*log k ≤ root (log k) ∧
      (root (log k))^96=k ∧ (root (log k))^32=exp (log k/3) := by
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have bounded := polynomial_domination (b:=1/96) (C:=1000000) (by norm_num) (by norm_num) 0
  have poly := polynomial_domination (b:=1/96) (C:=3^24) (by norm_num) (by positivity) 25
  have lin := polynomial_domination (b:=1/96) (C:=1) (by norm_num) zero_lt_one 1
  filter_upwards [top.eventually bounded,top.eventually poly,top.eventually lin,
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)] with k big cost plain large pos
  change 1000000*(log (k:ℝ))^0 ≤ _ at big
  have ek : exp (log (k:ℝ))=k := exp_log (by exact_mod_cast pos : (0:ℝ)<k)
  refine ⟨large,by simpa [root,div_eq_inv_mul] using big,by simpa [root,div_eq_inv_mul] using plain,?_,?_,?_⟩
  · change 3^24*(log (k:ℝ))^25 ≤ _ at cost
    simpa only [root,div_eq_inv_mul,Function.comp_apply,mul_one,←mul_assoc,mul_pow,pow_succ (log (k:ℝ)) 24] using cost
  · rw [root,←exp_nat_mul]
    convert ek using 1
    congr 1
    ring
  · rw [root,←exp_nat_mul]
    congr 1
    ring

#print axioms absorb
#print axioms rounded
#print axioms eventual_size

end Green39ThreeSetScales
