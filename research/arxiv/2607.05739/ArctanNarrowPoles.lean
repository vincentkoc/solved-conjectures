import ArctanAngleFourthOrder
import ArctanPoleDeterminant

/-! Logarithmic phase samples on the source's geometric grid. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

def scale (j : ℤ) := Real.exp ((j:ℝ)*(Real.pi/2)-phaseConstant)
def row (j : ℤ) := ⌊scale j⌋₊
def nearGrid (j : ℕ) : Prop := |angleSum (row j)-(j:ℝ)*(Real.pi/2)| ≤ 1/(row j:ℝ)^5

theorem row_tends : Tendsto (fun j : ℕ => row (j:ℤ)) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  apply Real.tendsto_exp_atTop.comp
  simp only [Int.cast_natCast]
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0<Real.pi/2)).atTop_add
    (tendsto_const_nhds (x := -phaseConstant))

theorem fifth_le_exponential : ∀ᶠ n : ℕ in atTop,(n:ℝ)^5≤(2:ℝ)^(n/8) := by
  have divInf : Tendsto (fun n : ℕ => n/8) atTop atTop :=
    tendsto_atTop.mpr (fun k => (eventually_ge_atTop (8*k)).mono fun n hn => by omega)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ)<2)).comp divInf
  have ev := lim.eventually_lt_const (by norm_num : (0:ℝ)<1/16^5)
  filter_upwards [ev,eventually_ge_atTop (8:ℕ)] with n hn hn8
  have expPos : 0<(2:ℝ)^(n/8) := by positivity
  change ((n/8:ℕ):ℝ)^5/(2:ℝ)^(n/8)<1/16^5 at hn
  have cap : (n:ℝ)≤16*((n/8:ℕ):ℝ) := by exact_mod_cast (by omega : n≤16*(n/8))
  have p := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) cap 5
  rw [mul_pow] at p
  linarith only [p,(div_lt_iff₀ expPos).mp hn]

theorem arctan_abs_bound (z : ℝ) : |Real.arctan z|≤|z| := by
  have pos (x : ℝ) (hx : 0≤x) : Real.arctan x≤x := by
    simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr hx) (Real.arctan_lt_pi_div_two x)
  rcases le_or_gt 0 z with h|h
  · simpa [abs_of_nonneg h,abs_of_nonneg (Real.arctan_nonneg.mpr h)] using pos z h
  · simpa [abs_of_nonpos h.le,abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using pos (-z) (by linarith)

def Placement : Prop := ∀ᶠ n : ℕ in atTop, IsIntegerValue n → ∃ j : ℕ,row j=n ∧ nearGrid j

end Arxiv.«2607.05739».PhaseDeterminant
end

/- A signed cubic displacement along the actual narrow phase grid. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

theorem scaled_phase_bound {j n : ℕ} (hn : 1≤n)
    (grid : |angleSum n-(j:ℝ)*(Real.pi/2)|≤1/(n:ℝ)^5) :
    let v := (n:ℝ)+1/2
    let s := (j:ℝ)*(Real.pi/2)-phaseConstant-Real.log v
    |v^4*(s-(5/24:ℝ)/v^2)+19/192|≤48016/(n:ℝ) := by
  intro v s
  let d := (j:ℝ)*(Real.pi/2)-angleSum n
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have vp : 0<v := by dsimp [v];positivity
  have pair := fourth_order n hn
  -- Multiply the fourth-order phase error by v⁴ before taking the grid limit.
  have id : v^4*(s-(5/24:ℝ)/v^2)+19/192=v^4*(d+centeredError n) := by
    dsimp only [s,d,centeredError,potential]
    change v^4*(_-5/24/v^2)+19/192=v^4*(_+(angleSum n-(Real.log v+5/24/v^2-19/192/v^4)-phaseConstant))
    field_simp [vp.ne']
    ring
  have dd : |d|≤1/(n:ℝ)^5 := by simpa only [d,abs_sub_comm] using grid
  have vcap : v^4≤16*(n:ℝ)^4 := by
    have h := pow_le_pow_left₀ vp.le (show v≤2*n by dsimp [v];linarith) 4
    norm_num [mul_pow] at h ⊢
    exact h
  rw [id,abs_mul,abs_of_nonneg (pow_nonneg vp.le _)]
  calc
    _ ≤ v^4*(|d|+|centeredError n|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (16*(n:ℝ)^4)*(1/(n:ℝ)^5+3000/(n:ℝ)^6) := by
      rw [abs_of_nonneg pair.1]
      exact mul_le_mul vcap (add_le_add dd pair.2) (add_nonneg (abs_nonneg _) pair.1) (by positivity)
    _ ≤ _ := by field_simp; nlinarith only [n1]

def poleCubic (j : ℕ) : ℝ :=
  (2*((row j:ℝ)+1/2)-2*scale j+(5/12:ℝ)/scale j)*(scale j)^3

theorem poleCubic_limit {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (grid : ∀ k,nearGrid (J k)) : Tendsto (fun k => poleCubic (J k)) atTop (𝓝 (13/192:ℝ)) := by
  let n := fun k => row (J k)
  let v := fun k => (n k:ℝ)+1/2
  let s := fun k => ((J k:ℕ):ℝ)*(Real.pi/2)-phaseConstant-Real.log (v k)
  have hN : Tendsto n atTop atTop := row_tends.comp hJ
  have hNr : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hv : Tendsto v atTop atTop := hNr.atTop_add (tendsto_const_nhds (x:=(1/2:ℝ)))
  have bound : ∀ᶠ k in atTop, |(v k)^4*(s k-(5/24:ℝ)/(v k)^2)+19/192|≤48016/(n k:ℝ) :=
    (hN.eventually_ge_atTop 1).mono fun k hk => scaled_phase_bound hk (grid k)
  have vanish : Tendsto (fun k => (v k)^4*(s k-(5/24:ℝ)/(v k)^2)+19/192) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using bound) (tendsto_const_nhds.div_atTop hNr)
  have target := vanish.sub_const (19/192:ℝ)
  have lim : Tendsto (fun k => (v k)^4*(s k-(5/24:ℝ)/(v k)^2)) atTop (𝓝 (-(19/192):ℝ)) := by
    simpa only [add_sub_cancel_right,zero_sub] using target
  have result := inverse_cubic hv lim
  have ident (k : ℕ) : v k*Real.exp (s k)=scale (J k) := by
    dsimp only [s,scale]
    rw [Real.exp_sub,Real.exp_log (by dsimp [v];positivity)]
    simp only [Int.cast_natCast]
    field_simp [show v k≠0 by dsimp [v];positivity]
  simp only [ident] at result
  norm_num only [show (2:ℝ)*(5/24)=5/12 by norm_num,show -(2:ℝ)*(-(19/192)+3*(5/24)^2/2)=13/192 by norm_num] at result
  exact result

end Arxiv.«2607.05739».PhaseDeterminant
end

#print axioms Arxiv.«2607.05739».PhaseDeterminant.row_tends
#print axioms Arxiv.«2607.05739».PhaseDeterminant.fifth_le_exponential
#print axioms Arxiv.«2607.05739».PhaseDeterminant.arctan_abs_bound
#print axioms Arxiv.«2607.05739».PhaseDeterminant.scaled_phase_bound
#print axioms Arxiv.«2607.05739».PhaseDeterminant.poleCubic_limit
