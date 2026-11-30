import SubprimeRayCounts
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact ordinary density along any primitive ray and realization of every prime as the
least-factor threshold. -/
namespace Arxiv.«1207.5099».DilationBasins
open Filter Topology Finset

theorem density {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2)
    {a : ℕ} (start : 1<a) :
    Tendsto (fun n : ℕ => (hitCount s a n : ℝ)/n) atTop
      (𝓝 (((period s).totient : ℝ)/period s)) := by
  let q := period s
  let f := q.totient
  have pos : 0<q := primorial_pos _
  have r := tendsto_mod_div_atTop_nhds_zero_nat pos
  have quot : Tendsto (fun n : ℕ => ((n/q : ℕ) : ℝ)*f/n) atTop (𝓝 ((f:ℝ)/q)) := by
    have lim := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop) |>.sub r).mul_const ((f:ℝ)/q)
    simp only [sub_zero,one_mul] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have ep : ((n%q:ℕ):ℝ) + q*((n/q:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n q
    have hn' : (n:ℝ)≠0 := by positivity
    have hq' : (q:ℝ)≠0 := by positivity
    field_simp
    linear_combination -(f:ℝ)*ep
  have top := quot.add r
  simp only [add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' quot top
  · filter_upwards with n
    have lo := (count_bounds ha hb hc start n).1
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast lo
  · filter_upwards with n
    have hi := (count_bounds ha hb hc start n).2
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hi

theorem factorBound_succ_prime {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) (k : ℕ) :
    (factorBound (k+1) s).Prime := by
  have p := Nat.minFac_prime (by omega : s.1+s.2≠1)
  induction k generalizing s with
  | zero => simpa [factorBound] using p
  | succ k ih =>
    have h := divide_positive ha hb
    have hq := ih h.1 h.2 (Nat.minFac_prime (by have := h.1;have := h.2;omega))
    change (max (s.1+s.2).minFac (factorBound (k+1) (divideStep s))).Prime
    rcases le_total (s.1+s.2).minFac (factorBound (k+1) (divideStep s)) with le|le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]

theorem threshold_prime {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2) : (threshold s).Prime := by
  unfold threshold
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*max s.1 s.2≠0)
  rw [hk]
  exact factorBound_succ_prime ha hb k

theorem factorBound_unit_le (k : ℕ) : factorBound k (1,1) ≤ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact max_le (by decide) (unit_fixed ▸ ih : factorBound k (divideStep (1,1)) ≤ 2)

theorem realizes_prime {p : ℕ} (hp : p.Prime) : threshold (1,p-1)=p := by
  have two := hp.two_le
  have add : 1+(p-1)=p := by omega
  have add' : (p-1)+1=p := by omega
  have f : divideStep (1,p-1)=(p-1,1) := by
    simp [divideStep,add,hp.minFac_eq,hp.pos]
  have f' : divideStep (p-1,1)=(1,1) := by
    simp [divideStep,add',hp.minFac_eq,hp.pos]
  let n := 2*max 1 (p-1)
  have hn : n=(n-2)+1+1 := by dsimp [n];omega
  change factorBound n (1,p-1)=p
  conv_lhs => rw [hn]
  simp only [factorBound,f,f',add,add',hp.minFac_eq]
  have h := factorBound_unit_le (n-2)
  omega


open Filter Topology Finset

noncomputable def rayDensity (s : ℕ × ℕ) : ℝ := ((period s).totient : ℝ)/period s

theorem rayDensity_pos (s : ℕ × ℕ) : 0<rayDensity s := by
  have h : 0<period s := primorial_pos _
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr h) (by exact_mod_cast h)

theorem primorial_ratio (n : ℕ) :
    ((primorial n).totient : ℝ)/primorial n =
      ∏ p ∈ Nat.primesLE n, (1-(p:ℝ)⁻¹) := by
  have rat := Nat.totient_eq_mul_prod_factors (primorial n)
  rw [primeFactors_primorial] at rat
  have real := congrArg (fun q : ℚ => (q:ℝ)) rat
  push_cast at real
  have h := primorial_pos n
  apply (div_eq_iff (by positivity)).mpr
  simpa [mul_comm] using real

theorem primorial_ratio_zero : Tendsto
    (fun n : ℕ => ((primorial (n-1)).totient : ℝ)/primorial (n-1)) atTop (𝓝 0) := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n)
  have nn (n : ℕ) : 0 ≤ f n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have divg := (not_summable_iff_tendsto_nat_atTop_of_nonneg nn).mp not_summable_one_div_on_primes
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp divg) (fun n => by positivity)
  intro n
  change ((primorial (n-1)).totient : ℝ)/primorial (n-1) ≤ Real.exp (-(∑ i ∈ range n, f i))
  rw [primorial_ratio,← Nat.primesBelow_eq_primesLE_sub_one]
  have parts : ∑ i ∈ range n, f i = ∑ p ∈ Nat.primesBelow n, (p:ℝ)⁻¹ := by
    simp [f,Nat.primesBelow_eq_filter_range,Finset.sum_filter,Set.indicator_apply,one_div]
  rw [parts,← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have two := (Nat.prime_of_mem_primesBelow hp).two_le
    have h : 1≤(p:ℝ) := by exact_mod_cast (by omega : 1≤p)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  · intro p hp
    linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)]

theorem arbitrarily_thin {ε : ℝ} (he : 0<ε) :
    ∃ p : ℕ, p.Prime ∧ 0<rayDensity (1,p-1) ∧ rayDensity (1,p-1)<ε := by
  have ev := primorial_ratio_zero.eventually (gt_mem_nhds he)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ev
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes n
  refine ⟨p,hp,rayDensity_pos _,?_⟩
  simpa [rayDensity,period,realizes_prime hp] using hn p hpN

#print axioms Arxiv.«1207.5099».DilationBasins.density
#print axioms Arxiv.«1207.5099».DilationBasins.factorBound_succ_prime
#print axioms Arxiv.«1207.5099».DilationBasins.threshold_prime
#print axioms Arxiv.«1207.5099».DilationBasins.factorBound_unit_le
#print axioms Arxiv.«1207.5099».DilationBasins.realizes_prime
#print axioms Arxiv.«1207.5099».DilationBasins.rayDensity_pos
#print axioms Arxiv.«1207.5099».DilationBasins.primorial_ratio
#print axioms Arxiv.«1207.5099».DilationBasins.primorial_ratio_zero
#print axioms Arxiv.«1207.5099».DilationBasins.arbitrarily_thin
end Arxiv.«1207.5099».DilationBasins
