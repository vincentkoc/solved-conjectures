import Mathlib

/-! Two-sided normalized cardinality at all multiples from a real leading
coefficient and a fourth-root error in an ordinary cyclic basis. -/
namespace Green33AllCofactorRepair
open Finset Filter
open scoped Pointwise Topology

theorem real_cofactor_padding (M : ℕ+) (c : ℝ) (hc : 0≤c) (K : ℕ) (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ P:ℕ+ in atTop,∃ b:ℕ,c*P.val.sqrt+(K:ℝ)*(P.val.sqrt.sqrt+1:ℕ)≤b ∧
      b≤(M*P).val ∧ |(b:ℝ)/Real.sqrt (M*P:ℕ+)-c/Real.sqrt M|<ε := by
  let r (P:ℕ+):=Real.sqrt (P:ℝ)
  let u (P:ℕ+):=Real.sqrt (r P)
  let v (P:ℕ+):=c*r P+(K:ℝ)*(u P+1)
  let b (P:ℕ+):=⌈v P⌉₊
  have pos (P:ℕ+) : 0<r P:=by dsimp [r];positivity
  have upos (P:ℕ+) : 0<u P:=Real.sqrt_pos.mpr (pos P)
  have R : Tendsto r atTop atTop:=Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have U : Tendsto u atTop atTop:=Real.tendsto_sqrt_atTop.comp R
  have invu : Tendsto (fun P:ℕ+=>(K:ℝ)/u P) atTop (𝓝 0):=tendsto_const_nhds.div_atTop U
  have invr : Tendsto (fun P:ℕ+=>((K:ℝ)+1)/r P) atTop (𝓝 0):=tendsto_const_nhds.div_atTop R
  have lo (P:ℕ+) : c≤(b P:ℝ)/r P:=by
    apply (le_div_iff₀ (pos P)).mpr
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) (by linarith [upos P]))).trans (Nat.le_ceil _)
  have hi (P:ℕ+) : (b P:ℝ)/r P≤c+(K:ℝ)/u P+((K:ℝ)+1)/r P:=by
    apply (div_le_iff₀ (pos P)).mpr
    have v0 : 0≤v P:=add_nonneg (mul_nonneg hc (pos P).le) (mul_nonneg (Nat.cast_nonneg K) (by linarith [upos P]))
    have bound:=Nat.ceil_lt_add_one v0
    have sq : u P^2=r P:=Real.sq_sqrt (pos P).le
    have eq : (c+(K:ℝ)/u P+((K:ℝ)+1)/r P)*r P=v P+1 := by
      dsimp only [v]
      field_simp [(pos P).ne',(upos P).ne']
      linear_combination -(K:ℝ)*sq
    rw [eq]
    exact bound.le
  have scale : Tendsto (fun P:ℕ+=>(b P:ℝ)/r P) atTop (𝓝 c):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ lo hi
    simpa using ((tendsto_const_nhds (x:=c)).add invu).add invr
  have normalized : Tendsto (fun P:ℕ+=>(b P:ℝ)/Real.sqrt (M*P:ℕ+)) atTop (𝓝 (c/Real.sqrt M)) := by
    refine (scale.div_const (Real.sqrt M)).congr (fun P=>?_)
    change _=(b P:ℝ)/Real.sqrt ((M.val*P.val:ℕ):ℝ)
    rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg M.val),div_div,mul_comm (r P)]
  have near:=Metric.tendsto_nhds.mp normalized ε eps
  filter_upwards [near,scale.eventually_lt_const (lt_add_one c),R.eventually_ge_atTop (c+1)] with P near cap large
  have lowroot : (P.val.sqrt:ℝ)≤r P:=Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' P.val)
  have lowfourth : (P.val.sqrt.sqrt:ℝ)≤u P:=Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' P.val.sqrt) lowroot)
  refine ⟨b P,?_,?_,by simpa only [Real.dist_eq] using near⟩
  · apply le_trans _ (Nat.le_ceil _)
    dsimp only [v]
    push_cast
    gcongr
  · have bound : (b P:ℝ)≤(P.val:ℝ):=by
      have sq : r P^2=(P.val:ℝ):=Real.sq_sqrt (by positivity)
      nlinarith only [(div_lt_iff₀ (pos P)).mp cap,mul_le_mul_of_nonneg_right large (pos P).le,sq]
    exact (show b P≤P.val by exact_mod_cast bound).trans (Nat.le_mul_of_pos_left _ M.pos)

#print axioms real_cofactor_padding
end Green33AllCofactorRepair
