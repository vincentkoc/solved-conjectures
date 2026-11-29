import Green33ReflectionEnergyWindow
import Green33ReflectionPowerWindow

/-! Full ordered-energy stability in the polynomial excess window. -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33TranslateOverlap Green33Multiplicity
open Green33BipartiteEnergy Green33TailEnergy
open scoped Pointwise Topology

theorem critical_energy {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)))
    (holes : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/(N i:ℝ)) atTop (𝓝 0))
    (cost : Tendsto (fun i => (sumExcess (A i):ℝ)/((A i).card:ℝ)^((6:ℝ)/5)) atTop (𝓝 0)) :
    Tendsto (fun i => variance (A i)/(N i:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (∑ t,(reps (A i) t:ℝ)^2)/(N i:ℝ)) atTop (𝓝 6) := by
  let k i := ((A i).card:ℝ)
  let q (i:ℕ) := (N i:ℝ)
  let e i := (sumExcess (A i):ℝ)
  let u i := (e i+1)^((1:ℝ)/6)
  have qp i : 0<q i := by dsimp [q];exact_mod_cast (N i).pos
  have qg := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have kg : Tendsto k atTop atTop := by
    apply (size.pos_mul_atTop (by positivity) (Real.tendsto_sqrt_atTop.comp qg)).congr
    intro i
    change (k i/Real.sqrt (q i))*Real.sqrt (q i)=k i
    field_simp [(Real.sqrt_pos.mpr (qp i)).ne']
  have one i : 1≤u i := Real.one_le_rpow (by dsimp only [e];linarith [Nat.cast_nonneg (α:=ℝ) (sumExcess (A i))]) (by norm_num)
  have pow6 i : e i≤u i^6 := by
    dsimp only [u];rw [←Real.rpow_mul_natCast (by dsimp [e];positivity)]
    norm_num
  have pow5 i : u i^5=(e i+1)^((5:ℝ)/6) := by
    dsimp only [u];rw [←Real.rpow_mul_natCast (by dsimp [e];positivity)]
    norm_num
  have rate := power_cost (k:=k) (E:=e) (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) kg cost
  simp_rw [←pow5] at rate
  obtain ⟨small,square⟩ := card_limits N (fun i => (A i).card) grow size
  have pay := rate.mul square
  norm_num at pay
  have bound := ((holes.const_mul 4).add (small.const_mul 5)).add (pay.const_mul 8)
  norm_num at bound
  have vl : Tendsto (fun i => variance (A i)/q i) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (qp i).le) _ bound
    filter_upwards [rate.eventually_lt_const (by norm_num : (0:ℝ)<1/6),kg.eventually_gt_atTop 0] with i fit kp
    have room : 6*u i^5≤k i := by
      have b := (div_lt_iff₀ kp).mp fit;linarith
    have ne : (A i).Nonempty := card_pos.mp (by dsimp only [k] at kp;exact_mod_cast kp)
    have b := div_le_div_of_nonneg_right (variance_scale (A i) ne (one i) (pow6 i) room) (qp i).le
    apply b.trans_eq
    change (4*_+5*k i+8*k i*u i^5)/q i=4*(_/q i)+5*(k i/q i)+8*(u i^5/k i*(k i^2/q i))
    field_simp [kp.ne',(qp i).ne']
    <;> ring
  refine ⟨vl,?_⟩
  have c := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop qg
  have l := (((((square.const_mul 5).sub (small.const_mul 4)).sub_const 4).add c).add vl)
  norm_num at l
  apply l.congr
  intro i
  rw [variance_eq,ZMod.card]
  change 5*(k i^2/q i)-4*(k i/q i)-4+4/q i+variance (A i)/q i=(5*k i^2-4*k i-4*q i+4+variance (A i))/q i
  field_simp [(qp i).ne']

#print axioms critical_energy
end Green33PolynomialReflection
