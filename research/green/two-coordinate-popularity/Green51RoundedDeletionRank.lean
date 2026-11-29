import Green51StarDeficitDensity

/-! # Rounding the critical matching rank in the deletion estimate -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51TwoPopular

def halfLength (n : ℕ) : ℕ := (542*n+1301)/1636+1

theorem rounded_rank (n : ℕ) : 542*n+1301 < 818*(2*(halfLength n+1)+1) := by
  unfold halfLength
  omega

theorem rounded_ratio (j : ℕ) : Tendsto (fun n : ℕ => ((2*halfLength n+j:ℕ):ℝ)/(n:ℝ))
    atTop (𝓝 (542/818:ℝ)) := by
  have tiny : Tendsto (fun n : ℕ => ((j:ℝ)+4)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(542/818:ℝ)))
    (show Tendsto (fun n : ℕ => 542/818+((j:ℝ)+4)/n) atTop (𝓝 (542/818:ℝ)) by
      simpa only [add_zero] using (tendsto_const_nhds (x:=(542/818:ℝ))).add tiny)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0<(n:ℝ) := by positivity
    rw [le_div_iff₀ np]
    have nat : 542*n ≤ 818*(2*halfLength n+j) := by unfold halfLength;omega
    have real : (542:ℝ)*n ≤ 818*((2*halfLength n+j:ℕ):ℝ) := by exact_mod_cast nat
    linarith only [real]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : 0<(n:ℝ) := by positivity
    rw [div_le_iff₀ np,add_mul,div_mul_cancel₀ _ np.ne']
    have nat : 818*(2*halfLength n+j) ≤ 542*n+818*(j+4) := by unfold halfLength;omega
    have real : (818:ℝ)*((2*halfLength n+j:ℕ):ℝ) ≤ 542*n+818*((j:ℝ)+4) := by exact_mod_cast nat
    linarith only [real]

theorem erasure_limit {ε η : ℕ→ℝ} {a c : ℝ}
    (loss : Tendsto (fun n : ℕ => sqrt (n:ℝ)*ε n) atTop (𝓝 c))
    (pop : Tendsto (fun n : ℕ => (n:ℝ)*sqrt (n:ℝ)*η n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (ε n+((2*halfLength n+2:ℕ):ℝ)*η n/2)*sqrt ((2*halfLength n+1:ℕ):ℝ))
      atTop (𝓝 ((c+(542/818:ℝ)*a/2)*sqrt (542/818:ℝ))) := by
  have sq := (continuous_sqrt.tendsto _).comp (rounded_ratio 1)
  have lim := (loss.add (((rounded_ratio 2).mul pop).div_const 2)).mul sq
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : (n:ℝ)≠0 := by positivity
  have sp := sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast hn : (1:ℝ)≤n))
  change (sqrt (n:ℝ)*ε n+(((2*halfLength n+2:ℕ):ℝ)/n)*((n:ℝ)*sqrt (n:ℝ)*η n)/2)*
    sqrt (((2*halfLength n+1:ℕ):ℝ)/n)=_
  rw [sqrt_div (Nat.cast_nonneg _)]
  field_simp <;>ring

end Green51TwoPopular

#print axioms Green51TwoPopular.halfLength
#print axioms Green51TwoPopular.rounded_rank
#print axioms Green51TwoPopular.rounded_ratio
#print axioms Green51TwoPopular.erasure_limit
