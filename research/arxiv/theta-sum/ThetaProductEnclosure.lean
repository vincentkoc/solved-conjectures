import ThetaPrimeConductorProduct

/-! Certified truncation of the prime-conductor constant at a finite prime threshold. -/
namespace Arxiv.«2501.03234».ThetaProductEnclosure
open Finset Filter Real ThetaPrimeConductorProduct ThetaFinitePhaseApproximation
open ThetaConductorFactorProduct ThetaLocalConductorFactor
noncomputable section

theorem partial_sum {Y : ℕ} (hY : 0<Y) (N : ℕ) :
    (∑ k∈range N,1/((Y:ℝ)+k+1)^2) ≤ 1/(Y:ℝ)-1/((Y:ℝ)+N) := by
  have hp := Nat.cast_pos (α:=ℝ).mpr hY
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ]
    let v := (Y:ℝ)+N
    have hv : 0<v := by dsimp [v];positivity
    have inc : 1/(v+1)^2 ≤ 1/v-1/(v+1) := by
      rw [show 1/v-1/(v+1)=1/(v*(v+1)) by field_simp;ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    change _+1/(v+1)^2 ≤ _
    dsimp [v] at inc
    simpa only [←add_assoc] using (by
      linarith only [ih,inc] : (∑ k∈range N,1/((Y:ℝ)+k+1)^2)+1/((Y:ℝ)+N+1)^2 ≤ 1/(Y:ℝ)-1/((Y:ℝ)+N+1))

theorem reciprocal {Y : ℕ} (hY : 0<Y) (s : Finset OddPrime) (hs : ∀ t∈s,Y<t.val) :
    ∑ t∈s,1/(t.val:ℝ)^2 ≤ 1/(Y:ℝ) := by
  let f := fun t : OddPrime => t.val-(Y+1)
  let N := 1+∑ j∈s,j.val
  have key (t) (ht : t∈s) : Y+f t+1=t.val := by dsimp [f];have := hs t ht;omega
  have inj : Set.InjOn f (s:Set OddPrime) := by
    intro i hi j hj e;apply Subtype.ext;rw [←key i hi,←key j hj,e]
  have sub : s.image f⊆range N := by
    rintro _ hn;obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have z := single_le_sum (f:=fun t : OddPrime => t.val) (fun _ _ => Nat.zero_le _) hj
    apply mem_range.mpr;dsimp [N,f];omega
  calc
    _ = ∑ k∈s.image f,1/((Y:ℝ)+k+1)^2 := by
      rw [sum_image inj]
      apply sum_congr rfl;intro t ht
      rw [show (Y:ℝ)+(f t:ℝ)+1=t.val by exact_mod_cast key t ht]
    _ ≤ ∑ k∈range N,1/((Y:ℝ)+k+1)^2 := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)
    _ ≤ 1/(Y:ℝ) := (partial_sum hY N).trans (sub_le_self _ (by positivity))

theorem one (t : OddPrime) : 1 ≤ factor t.val := (bounds (by exact_mod_cast t.property.2)).1
theorem nonneg (s : Finset OddPrime) : 0≤blockEnergy s := prod_nonneg (fun i _ => zero_le_one.trans (one i))

theorem lower (s : Finset OddPrime) : blockEnergy s ≤ productValue := by
  apply ge_of_tendsto (show Tendsto blockEnergy atTop (nhds productValue) from product.hasProd)
  filter_upwards [eventually_ge_atTop s] with t ht
  exact prod_le_prod_of_subset_of_one_le ht (fun i _ => zero_le_one.trans (one i)) (fun i _ _ => one i)

theorem tail {Y : ℕ} (hY : 0<Y) (s : Finset OddPrime) (h : ∀ t : OddPrime,t.val≤Y → t∈s) :
    productValue ≤ blockEnergy s*exp (12/Y) := by
  apply le_of_tendsto (show Tendsto blockEnergy atTop (nhds productValue) from product.hasProd)
  filter_upwards [eventually_ge_atTop s] with t ht
  let u := t\s
  have hu (j) (hj : j∈u) : Y<j.val := lt_of_not_ge (fun hn => (mem_sdiff.mp hj).2 (h j hn))
  have factorBound (j : OddPrime) : factor j.val ≤ exp (12/(j.val:ℝ)^2) := by
    have hb := (bounds (show 3≤(j.val:ℝ) by exact_mod_cast j.property.2)).2
    linarith only [Real.add_one_le_exp (12/(j.val:ℝ)^2),hb]
  have hprod : blockEnergy u ≤ exp (12/Y) := by
    calc _ ≤ ∏ j∈u,exp (12/(j.val:ℝ)^2) := prod_le_prod (fun j _ => zero_le_one.trans (one j)) (fun j _ => factorBound j)
         _ = exp (∑ j∈u,12/(j.val:ℝ)^2) := (Real.exp_sum _ _).symm
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have R := mul_le_mul_of_nonneg_left (reciprocal hY u hu) (by norm_num : (0:ℝ)≤12)
           simpa only [mul_sum,div_eq_mul_inv,one_mul] using R
  have eq : blockEnergy u*blockEnergy s=blockEnergy t := prod_sdiff ht
  rw [←eq,mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (nonneg s)

theorem rational {Y : ℕ} (hY : 12<Y) (s : Finset OddPrime) (h : ∀ t : OddPrime,t.val≤Y → t∈s) :
    8/π^2*blockEnergy s ≤ constant ∧ constant ≤ (8/π^2*blockEnergy s)*(Y/(Y-12):ℝ) := by
  constructor
  · exact mul_le_mul_of_nonneg_left (lower s) (by positivity)
  · have hp : (12:ℝ)<Y := by exact_mod_cast hY
    have hy : (0:ℝ)<Y := by linarith
    have A := Real.exp_bound_div_one_sub_of_interval (show 0≤12/(Y:ℝ) by positivity) ((div_lt_one hy).mpr hp)
    have eq : 1/(1-12/(Y:ℝ))=Y/(Y-12) := by field_simp
    rw [eq] at A
    have E := (tail (by omega : 0<Y) s h).trans (mul_le_mul_of_nonneg_left A (nonneg s))
    simpa only [constant,mul_assoc] using mul_le_mul_of_nonneg_left E (show 0≤8/π^2 by positivity)

#print axioms lower
#print axioms tail
#print axioms rational
end
end Arxiv.«2501.03234».ThetaProductEnclosure
