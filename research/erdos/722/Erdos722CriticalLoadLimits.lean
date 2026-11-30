import Erdos722CriticalPairCensus
import Erdos722BoundedOrbitSignatures

/-! The two leading point loads at width twice the rank. -/
namespace Erdos722.CriticalOrbitPacking
open Filter Topology HigherRegularPacking
noncomputable section

def disjointLoad (v r : ℕ) : ℝ :=
  2*((2*r:ℕ):ℝ)*(capacity v (2*r) r)^2/((v-2*r).choose (2*r):ℝ)

def stableLoad (v r : ℕ) : ℝ :=
  capacity v (2*r) r * max ((2*r:ℕ)*(stableBound v r:ℝ)) ((v:ℝ)*stableBound v (r-1)) /
    (v.choose (2*r):ℝ)

theorem capacity_scale (r : ℕ) :
    Tendsto (fun v : ℕ => capacity v (2*r) r/(v:ℝ)^r) atTop
      (𝓝 (1/((2*r).choose r:ℝ)/r.factorial)) := by
  have l := (normalized_shifted_choose 0 r).div_const ((2*r).choose r:ℝ)
  rw [show 1/(r.factorial:ℝ)/((2*r).choose r:ℝ)=1/((2*r).choose r:ℝ)/r.factorial by ring] at l
  apply l.congr'
  exact Filter.Eventually.of_forall (fun v => by simp only [capacity,Nat.sub_zero];ring)

private theorem middle_factorial (r : ℕ) :
    ((2*r).factorial:ℝ)=(2*r).choose r * ((r.factorial:ℝ)^2) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=2*r) (k:=r) (by omega)
  rw [show 2*r-r=r by omega] at h
  exact_mod_cast (by simpa [pow_two,Nat.mul_assoc] using h.symm :
      (2*r).factorial=(2*r).choose r*r.factorial^2)

theorem disjoint_load_limit (r : ℕ) :
    Tendsto (fun v : ℕ => disjointLoad v r) atTop (𝓝 (2*((2*r:ℕ):ℝ)/((2*r).choose r:ℝ))) := by
  have d := normalized_shifted_choose (2*r) (2*r)
  have bp : (0:ℝ)<(2*r).choose r := by exact_mod_cast Nat.choose_pos (show r≤2*r by omega)
  have l := ((tendsto_const_nhds (x:=2*((2*r:ℕ):ℝ))).mul ((capacity_scale r).pow 2)).div d (by positivity)
  have eq : 2*((2*r:ℕ):ℝ)*(1/((2*r).choose r:ℝ)/r.factorial)^2/(1/((2*r).factorial:ℝ)) =
      2*((2*r:ℕ):ℝ)/((2*r).choose r:ℝ) := by
    rw [middle_factorial]
    field_simp
  rw [eq] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with v hv
  have vp : (v:ℝ)≠0 := by exact_mod_cast hv.ne'
  change 2*((2*r:ℕ):ℝ)*(capacity v (2*r) r/(v:ℝ)^r)^2 /
    (((v-2*r).choose (2*r):ℝ)/(v:ℝ)^(2*r))=_
  rw [show (v:ℝ)^(2*r)=((v:ℝ)^r)^2 by rw [←pow_mul,Nat.mul_comm]]
  simp [disjointLoad,div_pow,div_div_div_cancel_right₀,mul_div_assoc,vp]

theorem stable_load_limit {r : ℕ} (hr : 2≤r) :
    Tendsto (fun v : ℕ => stableLoad v r) atTop (𝓝 ((2*r:ℕ)*(1/2:ℝ)^r)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let r := j+1
  have R : r.factorial = r*j.factorial := Nat.factorial_succ j
  have b : (0:ℝ)<(2*r).choose r := by exact_mod_cast Nat.choose_pos (show r≤2*r by omega)
  have lim₁ := (tendsto_const_nhds (x:=((2*r:ℕ):ℝ))).mul (stable_scale r (by dsimp [r];omega))
  have lim₂ := stable_scale j (by omega)
  have eq : ((2*r:ℕ):ℝ)*((1/2:ℝ)^r/r.factorial)=(1/2:ℝ)^j/j.factorial := by
    rw [R,Nat.cast_mul,show (1/2:ℝ)^r=(1/2:ℝ)^j*(1/2) from pow_succ ..]
    have rp : (r:ℝ)≠0 := by dsimp [r];positivity
    push_cast
    field_simp
  rw [←eq] at lim₂
  have span := (lim₁.max lim₂)
  rw [max_self] at span
  have den : Tendsto (fun v : ℕ => (v.choose (2*r):ℝ)/(v:ℝ)^(2*r)) atTop (𝓝 (1/((2*r).factorial:ℝ))) :=
    by simpa using normalized_shifted_choose 0 (2*r)
  have l := ((capacity_scale r).mul span).div den (by positivity)
  have eq' : (1/((2*r).choose r:ℝ)/r.factorial)*(((2*r:ℕ):ℝ)*((1/2:ℝ)^r/r.factorial)) /
      (1/((2*r).factorial:ℝ))=(2*r:ℕ)*(1/2:ℝ)^r := by
    rw [middle_factorial]
    field_simp
  rw [eq'] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with v hv
  have vp : (0:ℝ)<v := by exact_mod_cast hv
  have pv : (v:ℝ)^r=(v:ℝ)^j*v := pow_succ ..
  have second : (stableBound v j:ℝ)/(v:ℝ)^j=(v:ℝ)*stableBound v j/(v:ℝ)^r := by
    rw [pv];field_simp
  change (capacity v (2*r) r/(v:ℝ)^r)*max (((2*r:ℕ):ℝ)*((stableBound v r:ℝ)/(v:ℝ)^r))
    ((stableBound v j:ℝ)/(v:ℝ)^j) / ((v.choose (2*r):ℝ)/(v:ℝ)^(2*r))=stableLoad v r
  rw [second,←mul_div_assoc,max_div_div_right (by positivity : (0:ℝ)≤(v:ℝ)^r)]
  rw [show (v:ℝ)^(2*r)=((v:ℝ)^r)^2 by rw [←pow_mul,Nat.mul_comm]]
  simp [stableLoad, r,div_mul_div_comm, pow_two, div_div_div_cancel_right₀, vp.ne']

#print axioms capacity_scale
#print axioms disjoint_load_limit
#print axioms stable_load_limit
end
end Erdos722.CriticalOrbitPacking
