import Green33DilatedCounts

/-! Normalizing the finite estimates needs only a sublinear squared
deficit. Both the Green coefficient and the relative error then follow. -/
namespace Green33DilatedProfile
open Filter
open scoped Topology
variable {ι:Type} {l:Filter ι}

theorem scale_limits (q k H:ι→ℕ) (grow:Tendsto k l atTop)
    (positive:∀ i,0<k i) (order:∀ i,2*q i≤k i^2+2)
    (budget:∀ i,k i^2≤2*q i+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(k i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i=>(k i:ℝ)^2/(q i:ℝ)) l (𝓝 2) ∧
    Tendsto (fun i=>(k i:ℝ)*(H i+6)/(q i:ℝ)) l (𝓝 0) ∧
    Tendsto (fun i=>(1:ℝ)/(q i:ℝ)) l (𝓝 0) ∧
    ∀ᶠ i in l,4*H i+1≤k i := by
  have big: Tendsto (fun i=>(k i:ℝ)) l atTop:=tendsto_natCast_atTop_atTop.comp grow
  have inv:Tendsto (fun i=>(1:ℝ)/(k i:ℝ)) l (𝓝 0):=tendsto_const_nhds.div_atTop big
  have pos (i:ι):(0:ℝ)<k i:=by exact_mod_cast positive i
  have nz (i:ι):(k i:ℝ)≠0:=(pos i).ne'
  have hh:Tendsto (fun i=>(H i:ℝ)/(k i:ℝ)^2) l (𝓝 0):=by
    convert small.mul inv using 1
    · ext i;ring
    · norm_num
  have ii:Tendsto (fun i=>(1:ℝ)/(k i:ℝ)^2) l (𝓝 0):=by
    simpa only [div_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)] using inv.pow 2
  have near:Tendsto (fun i=>(q i:ℝ)/(k i:ℝ)^2) l (𝓝 (1/2)):=by
    have lo:Tendsto (fun i=>(1-(H i:ℝ)/(k i:ℝ)^2)/2) l (𝓝 (1/2:ℝ)):=by
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub hh).div_const 2
    have hi:Tendsto (fun i=>(1:ℝ)/2+1/(k i:ℝ)^2) l (𝓝 (1/2:ℝ)):=by
      simpa using (tendsto_const_nhds.add ii)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    · intro i
      have b:(k i:ℝ)^2≤2*q i+H i:=by exact_mod_cast budget i
      have v:=div_le_div_of_nonneg_right b (sq_nonneg (k i:ℝ))
      rw [div_self (pow_ne_zero 2 (nz i)),add_div,mul_div_assoc] at v
      linarith only [v]
    · intro i
      have b:2*(q i:ℝ)≤(k i:ℝ)^2+2:=by exact_mod_cast order i
      have v:=div_le_div_of_nonneg_right b (sq_nonneg (k i:ℝ))
      rw [add_div,div_self (pow_ne_zero 2 (nz i)),mul_div_assoc,show (2:ℝ)/(k i:ℝ)^2=2*(1/(k i:ℝ)^2) by ring] at v
      linarith only [v]
  have sq:Tendsto (fun i=>(k i:ℝ)^2/(q i:ℝ)) l (𝓝 2):=by
    simpa using near.inv₀ (by norm_num)
  refine ⟨sq,?_,?_,?_⟩
  · have w:= (small.add (inv.const_mul 6)).mul sq
    convert w using 1
    · ext i
      field_simp [nz i]
    · norm_num
  · have w:=ii.mul sq
    convert w using 1
    · ext i;field_simp [nz i]
    · norm_num
  · have ratio:=small.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
    filter_upwards [ratio] with i h
    have a:= (div_lt_iff₀ (pos i)).mp h
    have b:4*(H i:ℝ)<k i:=by linarith only [a]
    have hnat:4*H i<k i:=by exact_mod_cast b
    omega

#print axioms scale_limits
end Green33DilatedProfile
