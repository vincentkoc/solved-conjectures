import Green39ThreeSetScales

/-! # Rounding and exponential scales for a fixed number of sumset tests -/

open Real Filter Topology Green39TripleEntropy

namespace Green39ManyTestScales

def degree (h : ℕ) := 8*(h+1)
def depth (h : ℕ) := degree h+2
def limit (h : ℕ) := 4*degree h*(h+2)+1
noncomputable def root (h : ℕ) (z : ℝ) := exp (z/degree h)
noncomputable def branches (t : ℝ) : ℕ := ⌈t⌉₊
noncomputable def half (t : ℝ) : ℕ := ⌈t^3⌉₊
noncomputable def probes (t : ℝ) : ℕ := ⌈t^8⌉₊

theorem size (h : ℕ) (C : ℝ) (cp : 0<C) :
    ∀ᶠ k : ℕ in atTop, let z := log (k:ℝ); let t := root h z
      1≤z ∧ C≤t ∧ z≤t ∧ (3*z)^(depth h+depth h)*z≤t ∧
      t^(degree h)=k ∧ t^8=exp (z/((h:ℝ)+1)) := by
  let D := degree h
  let L := depth h+depth h
  have dn : 0<degree h := by simp [degree]
  have dr : (0:ℝ)<D := by exact_mod_cast dn
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rate : (0:ℝ)<(D:ℝ)⁻¹ := inv_pos.mpr dr
  filter_upwards [top.eventually (polynomial_domination (b:=(D:ℝ)⁻¹) rate cp 0),
    top.eventually (polynomial_domination (b:=(D:ℝ)⁻¹) (C:=3^L) rate (by positivity) (L+1)),
    top.eventually (polynomial_domination (b:=(D:ℝ)⁻¹) (C:=1) rate zero_lt_one 1),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)] with k big poly lin zz pos
  have ek : exp (log (k:ℝ))=k := exp_log (by exact_mod_cast pos : (0:ℝ)<k)
  refine ⟨zz,by simpa [root,div_eq_inv_mul,D] using big,by simpa [root,div_eq_inv_mul,D] using lin,?_,?_,?_⟩
  · change 3^L*(log (k:ℝ))^(L+1) ≤ _ at poly
    simpa only [root,div_eq_inv_mul,mul_pow,pow_succ (log (k:ℝ)) L,mul_assoc,D,L,Function.comp_apply] using poly
  · change (exp (log (k:ℝ)/D))^D=k
    rw [←exp_nat_mul,show (D:ℝ)*(log (k:ℝ)/D)=log (k:ℝ) by field_simp,ek]
  · change (exp (log (k:ℝ)/degree h))^8=_
    rw [←exp_nat_mul]
    congr 1
    dsimp [degree]
    push_cast
    field_simp

#print axioms size

end Green39ManyTestScales
