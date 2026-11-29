import Erdos478ReflectedCountCost

/-! A second-order factorial deficit for many primes below every sufficiently large cutoff. -/
namespace Erdos478.ReflectedOrbit
open Real Filter Finset EffectiveResolvent
open scoped Classical
noncomputable section

private theorem log_eight : log 8=3*log 2 := by
  rw [show (8:ℝ)=2^3 by norm_num,log_pow]
  norm_num

private theorem loglog_tends : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Below each sufficiently large cutoff, all the counted primes split the same
gap list with distinct roots. Each has at least the displayed quadratic deficit. -/
theorem abundant_reflected_gaps (d N : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0<log T ∧ ∃ n≥N, 0<n ∧
        2*T ≤ (n:ℝ)*(n+1)*(log T-log (log T)+log 8-3+4*log 2/d+ε) ∧
        2^(2^(n*(n+1)/d)) < ((range (X+1)).filter (CompleteEvenWitness n)).card := by
  let δ := ε/4
  have pos : 0<δ := by dsimp [δ]; positivity
  let c := 2*log 2-3+4*log 2/d+3*δ
  obtain ⟨B,inv⟩ := invert_mass_log c δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (successor_count_cost d pos)
  let M := max (max K N) 1
  filter_upwards [eventually_ge_atTop (orbitCeiling M (witnessBudget M d)),eventually_ge_atTop 2,
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)]
    with X lower hx tp big
  let T := log (log X)
  change 0<T at tp
  change max B 1≤log T at big
  obtain ⟨n,hn,left,right⟩ := orbit_bracket d M X lower
  have nK := ((le_max_left K N).trans (le_max_left ..)).trans hn
  have nN := ((le_max_right K N).trans (le_max_left ..)).trans hn
  have np : 0<n := (le_max_right ..).trans hn
  have fpos : 0<(n:ℝ)*(n+1) := by exact mul_pos (Nat.cast_pos.mpr np) (by positivity)
  have raw := hK n nK X (by omega) right.le
  have high := inv ((n:ℝ)*(n+1)) T fpos tp ((le_max_left ..).trans big) raw
  refine ⟨zero_lt_one.trans_le ((le_max_right ..).trans big),n,nN,np,?_,count_reflected_cutoff np left⟩
  apply high.trans_eq
  dsimp [c,δ]
  rw [log_eight]
  ring

/-- A cofinal strengthening on the exact prime filter and factorial image of Erdős 478. -/
theorem frequently_reflected_deficit {ε : ℝ} (hε : 0<ε) :
    ∃ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, let T := log (log p)
      0<log T ∧ 2*T ≤ (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ)*
        (log T-log (log T)+log 8-3+ε) := by
  let δ := ε/3
  have pos : 0<δ := by dsimp [δ]; positivity
  let c := 2*log 2-3+2*δ
  obtain ⟨B,inv⟩ := invert_mass_log c δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (orbit_count_cost 0 pos)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((loglog_tends.eventually_gt_atTop 0).and
    ((tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)))
  apply frequently_inf_principal.mpr
  apply frequently_atTop'.mpr
  intro N
  let n := max (max K L) N + 1
  have np : 0<n := Nat.zero_lt_succ _
  obtain ⟨p,limit,prime,_,_,count⟩ := orbit_deficit_ceiling n np
  have nle : n≤n*(n+1) := by simpa using Nat.mul_le_mul_left n (show 1≤n+1 by omega)
  have nlt : n<p := by omega
  have maxlt : max (max K L) N<n := Nat.lt_succ_self _
  have nK := ((le_max_left K L).trans (le_max_left ..)).trans maxlt.le
  have nL := ((le_max_right K L).trans (le_max_left ..)).trans maxlt.le
  have pN := ((le_max_right (max K L) N).trans_lt maxlt).trans nlt
  let T := log (log p)
  obtain ⟨tp,big⟩ := hL p (nL.trans nlt.le)
  change 0<T at tp
  change max B 1≤log T at big
  have ceiling : p≤orbitCeiling n (witnessBudget n 0) := by
    apply limit.trans (Nat.pow_le_pow_right (by decide) ?_)
    have grow : (2*n+4)^34≤(2*n+4)^38 := Nat.pow_le_pow_right (by omega) (by decide)
    have last := Nat.one_le_pow 2 (witnessBudget n 0+1) (Nat.succ_pos _)
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right ((orbitDegree n)^2) grow) last
  have raw := hK n nK p prime.one_lt ceiling
  simp only [Nat.cast_zero,div_zero,add_zero] at raw
  have fp : 0<(n:ℝ)*(n+1) := mul_pos (Nat.cast_pos.mpr np) (by positivity)
  have high := inv _ T fp tp ((le_max_left ..).trans big) (by convert raw using 1; dsimp [c]; ring)
  let a := log T-log (log T)+log 8-3+ε
  have final : 2*T≤(n:ℝ)*(n+1)*a := high.trans_eq (by dsimp [a,c,δ]; rw [log_eight]; ring)
  have apos : 0≤a := by by_contra! neg; linarith [mul_neg_of_pos_of_neg fp neg]
  have realDef : (n:ℝ)*(n+1) ≤ (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ) := by
    exact_mod_cast (by omega : n*(n+1)≤p-1-((Ico 1 p).image (fun j => j.factorial % p)).card)
  exact ⟨p,pN,prime,zero_lt_one.trans_le ((le_max_right ..).trans big),
    final.trans (mul_le_mul_of_nonneg_right realDef apos)⟩

#print axioms abundant_reflected_gaps
#print axioms frequently_reflected_deficit
end
end Erdos478.ReflectedOrbit