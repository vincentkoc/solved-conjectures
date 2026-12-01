import Erdos478FourfoldLogarithmicScale

/-! The linear orbit ceiling gives a coefficient-four deficit below every sufficiently large cutoff and along a cofinal prime subsequence. The cutoff selection follows the earlier reflected-orbit count. -/
namespace Erdos478.TrimmedSchur
open Real Filter Finset EffectiveResolvent ReflectedOrbit
open scoped Classical
noncomputable section

theorem invert_four (c ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ,∀ x T : ℝ,0 < x → 0 < T → B ≤ log T → 4*T ≤ x*(log x+c) →
      4*T ≤ x*(log T-log (log T)+c+2*log 2+ε) := by
  obtain ⟨B,h⟩ := invert_mass_log c ε hε
  refine ⟨max B 1,?_⟩
  intro x T xp tp big raw
  have lt : 0 < log T := zero_lt_one.trans_le ((le_max_right ..).trans big)
  have higher : log T ≤ log (2*T) := log_le_log tp (by linarith)
  have hh := h x (2*T) xp (by positivity) (((le_max_left ..).trans big).trans higher) (by linarith only [raw])
  have ll := log_le_log lt higher
  rw [log_mul (by norm_num : (2:ℝ)≠0) tp.ne'] at hh
  have incl : log 2+log T-log (log (2*T))+c+log 2+ε ≤ log T-log (log T)+c+2*log 2+ε := by linarith
  have smaller := mul_le_mul_of_nonneg_left incl xp.le
  rw [log_mul (by norm_num : (2:ℝ)≠0) tp.ne'] at smaller
  linarith only [hh,smaller]
theorem log_sixteen : log 16=4*log 2 := by
  rw [show (16:ℝ)=2^4 by norm_num,log_pow]
  norm_num

theorem loglog_tends : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Below each sufficiently large cutoff, all the counted primes split the same
gap list with distinct roots. Each has at least the displayed quadratic deficit. -/
theorem abundant_linear_gaps (d N : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0<log T ∧ ∃ n≥N, 0<n ∧
        4*T ≤ (n:ℝ)*(n+1)*(log T-log (log T)+log 16-3+4*log 2/d+ε) ∧
        2^(2^(n*(n+1)/d)) < ((range (X+1)).filter (CompleteEvenWitness n)).card := by
  let δ := ε/4
  have pos : 0<δ := by dsimp [δ]; positivity
  let c := 2*log 2-3+4*log 2/d+3*δ
  obtain ⟨B,inv⟩ := invert_four c δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (four_successor_cost d pos)
  let M := max (max K N) 1
  filter_upwards [eventually_ge_atTop (linearCeiling M (witnessBudget M d)),eventually_ge_atTop 2,
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)]
    with X lower hx tp big
  let T := log (log X)
  change 0<T at tp
  change max B 1≤log T at big
  obtain ⟨n,hn,left,right⟩ := bracket d M X lower
  have nK := ((le_max_left K N).trans (le_max_left ..)).trans hn
  have nN := ((le_max_right K N).trans (le_max_left ..)).trans hn
  have np : 0<n := (le_max_right ..).trans hn
  have fpos : 0<(n:ℝ)*(n+1) := by exact mul_pos (Nat.cast_pos.mpr np) (by positivity)
  have raw := hK n nK X (by omega) right.le
  have high := inv ((n:ℝ)*(n+1)) T fpos tp ((le_max_left ..).trans big) raw
  refine ⟨zero_lt_one.trans_le ((le_max_right ..).trans big),n,nN,np,?_,count_at_cutoff np left⟩
  apply high.trans_eq
  dsimp [c,δ]
  rw [log_sixteen]
  ring

/-- A cofinal strengthening on the exact prime filter and factorial image of Erdős 478. -/
theorem frequently_fourfold_deficit {ε : ℝ} (hε : 0<ε) :
    ∃ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, let T := log (log p)
      0<log T ∧ 4*T ≤ (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ)*
        (log T-log (log T)+log 16-3+ε) := by
  let δ := ε/3
  have pos : 0<δ := by dsimp [δ]; positivity
  let c := 2*log 2-3+2*δ
  obtain ⟨B,inv⟩ := invert_four c δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (four_count_cost 0 pos)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((loglog_tends.eventually_gt_atTop 0).and
    ((tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)))
  apply frequently_inf_principal.mpr
  apply frequently_atTop'.mpr
  intro N
  let n := max (max K L) N + 1
  have np : 0<n := Nat.zero_lt_succ _
  obtain ⟨p,limit,prime,_,_,count⟩ := linear_orbit_prime n np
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
  have ceiling : p≤linearCeiling n (witnessBudget n 0) := by
    apply limit.trans (Nat.pow_le_pow_right (by decide) ?_)
    change (2*n+4)^18*orbitDegree n ≤ (2*n+4)^19*orbitDegree n*(witnessBudget n 0+1)
    have grow : (2*n+4)^18 ≤ (2*n+4)^19 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.mul_le_mul_right _ grow).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have raw := hK n nK p prime.one_lt ceiling
  simp only [Nat.cast_zero,div_zero,add_zero] at raw
  have fp : 0<(n:ℝ)*(n+1) := mul_pos (Nat.cast_pos.mpr np) (by positivity)
  have high := inv _ T fp tp ((le_max_left ..).trans big) (by convert raw using 1; dsimp [c]; ring)
  let a := log T-log (log T)+log 16-3+ε
  have final : 4*T≤(n:ℝ)*(n+1)*a := high.trans_eq (by dsimp [a,c,δ]; rw [log_sixteen]; ring)
  have apos : 0≤a := by by_contra! neg; linarith [mul_neg_of_pos_of_neg fp neg]
  have realDef : (n:ℝ)*(n+1) ≤ (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ) := by
    exact_mod_cast (by omega : n*(n+1)≤p-1-((Ico 1 p).image (fun j => j.factorial % p)).card)
  exact ⟨p,pN,prime,zero_lt_one.trans_le ((le_max_right ..).trans big),
    final.trans (mul_le_mul_of_nonneg_right realDef apos)⟩

#print axioms invert_four
#print axioms log_sixteen
#print axioms loglog_tends
#print axioms abundant_linear_gaps
#print axioms frequently_fourfold_deficit
end
end Erdos478.TrimmedSchur
