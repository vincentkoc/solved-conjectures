import Erdos478SquareRootLengthBudget

/-! Beyond every sufficiently large cutoff threshold, many primes realise the
factorial deficit and all periods in the same growing initial segment. The
conclusion counts the qualifying primes up to the cutoff. -/
namespace Erdos478.PeriodWitness
open Finset Real Filter EffectiveResolvent ReflectedOrbit TrimmedSchur
open scoped Classical
noncomputable section

theorem abundant_schedules (d N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0 < log T ∧ ∃ n ≥ N, 2 ≤ n ∧
        4*T ≤ (tailMass n (Nat.sqrt n):ℝ)*(log T-log (log T)+log 16-3+4*log 2/d+ε) ∧
        2^(2^(n*(n+1)/d)) < ((range (X+1)).filter (ProgressionWitness n (Nat.sqrt n))).card := by
  let δ := ε/5
  have pos : 0<δ := by dsimp [δ];positivity
  let c := 2*log 2-3+4*log 2/d+3*δ
  obtain ⟨B,inv⟩ := invert_four (c+δ) δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((four_successor_cost d pos).and (absorb_removed_mass c pos))
  let M := max (max K N) 2
  filter_upwards [eventually_ge_atTop (linearCeiling M (witnessBudget M d)),eventually_ge_atTop 2,
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)]
    with X lower hx tp big
  let T := log (log X)
  change 0<T at tp
  change max B 1≤log T at big
  obtain ⟨n,hn,left,right⟩ := TrimmedSchur.bracket d M X lower
  have nK := ((le_max_left K N).trans (le_max_left ..)).trans hn
  have nN := ((le_max_right K N).trans (le_max_left ..)).trans hn
  have np : 2≤n := (le_max_right ..).trans hn
  have mp : 0<(tailMass n (Nat.sqrt n):ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0<n) (retained_large np).2)
  obtain ⟨cost,absorb⟩ := hK n nK
  have raw := (cost X (by omega) right.le).trans absorb
  have high := inv _ T mp tp ((le_max_left ..).trans big) (by simpa only [add_assoc] using raw)
  refine ⟨zero_lt_one.trans_le ((le_max_right ..).trans big),n,nN,np,?_,count_up_to (Nat.sqrt_lt_self np) left⟩
  apply high.trans_eq
  dsimp [c,δ]
  rw [log_sixteen]
  ring

/-- Every counted prime is 1 modulo each positive order 2j throughout the
displayed real cutoff window for j. All those orders hold simultaneously. -/
theorem abundant_progression_deficit {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ X : ℕ in atTop, let T := log (log X)
      exp (exp (γ*T/log T)) ≤
        (((range (X+1)).filter fun p ↦ p.Prime ∧
          (∀ j : ℕ, 0 < j → (j:ℝ)^4 ≤ T/log T → 2*j ∣ p-1) ∧
          4*T ≤ (p-1-((Ico 1 p).image (fun j ↦ j.factorial % p)).card : ℕ)*
            (log T-log (log T)+log 16-3+ε)).card : ℝ) := by
  obtain ⟨d,large⟩ := exists_nat_gt (8*log 2/ε)
  have dp : 0<(d:ℝ) := lt_trans (by positivity) large
  have dn : 0<d := by exact_mod_cast dp
  have cost : 4*log 2/d≤ε/2 := by
    apply (div_le_iff₀ dp).mpr
    linarith only [(div_lt_iff₀ hε).mp large]
  let γ : ℝ := 1/(2*d)
  refine ⟨γ,by dsimp [γ];positivity,?_⟩
  filter_upwards [abundant_schedules d (2*d) (half_pos hε),
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp (tendsto_log_atTop.comp loglog_tends)).eventually_ge_atTop
      (log 16-3+ε)] with X important positive largeLog
  let T := log (log X)
  let a := log T-log (log T)+log 16-3+ε
  change 0<T at positive
  change log 16-3+ε≤log (log T) at largeLog
  obtain ⟨tp,n,hd,hn,hl,count⟩ := important
  change 0<log T at tp
  let Q := n*(n+1)
  let M := tailMass n (Nat.sqrt n)
  have mpos : 0<(M:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0<n) (retained_large hn).2)
  have hMA : 4*T≤(M:ℝ)*a := by
    apply hl.trans (mul_le_mul_of_nonneg_left ?_ mpos.le)
    dsimp [a,T]
    linarith only [cost]
  have apos : 0≤a := by by_contra! neg;linarith [mul_neg_of_pos_of_neg mpos neg]
  have upper : a≤log T := by dsimp [a];linarith only [largeLog]
  have mq : (M:ℝ)≤(Q:ℝ) := by exact_mod_cast (Nat.sub_le _ _ : M≤Q)
  have qscale := hMA.trans (mul_le_mul mq upper apos (Nat.cast_nonneg Q))
  have scaled : 4*T≤(n:ℝ)*(n+1)*log T := by simpa [Q] using qscale
  have counts := count_exponential (n:=Q) dn (hd.trans (by
    change n≤n*(n+1)
    simpa using Nat.mul_le_mul_left n (show 1≤n+1 by omega)))
  have lower : γ*T/log T≤2*(Q:ℝ)/(16*d) := by
    dsimp [γ]
    field_simp [dp.ne',tp.ne']
    linarith only [qscale]
  apply (exp_le_exp.mpr (exp_le_exp.mpr lower)).trans (counts.trans ?_)
  have subsets : ((range (X+1)).filter (ProgressionWitness n (Nat.sqrt n))) ⊆
      ((range (X+1)).filter fun p ↦ p.Prime ∧
        (∀ j : ℕ, 0 < j → (j:ℝ)^4 ≤ T/log T → 2*j ∣ p-1) ∧ 4*T ≤
        (p-1-((Ico 1 p).image (fun j ↦ j.factorial % p)).card : ℕ)*a) := by
    intro p hp
    obtain ⟨hpX,prime,period,deficit⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpX,prime,fun j hj hw ↦ period j hj (index_from_cost tp scaled hw),
      hMA.trans (mul_le_mul_of_nonneg_right ?_ apos)⟩
    exact_mod_cast (by dsimp [M];omega : M≤p-1-((Ico 1 p).image (fun j ↦ j.factorial % p)).card)
  exact_mod_cast count.le.trans (card_le_card subsets)

/-- The same moving divisibilities and coefficient-four bound hold
cofinally with the scale measured at the prime itself. -/
theorem frequently_progression_deficit {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, let T := log (log p)
      0 < log T ∧ (∀ j : ℕ, 0 < j → (j:ℝ)^4 ≤ T/log T → 2*j ∣ p-1) ∧
      4*T ≤ (p-1-((Ico 1 p).image (fun j ↦ j.factorial % p)).card : ℕ)*
        (log T-log (log T)+log 16-3+ε) := by
  let δ := ε/4
  have pos : 0<δ := by dsimp [δ];positivity
  let c := 2*log 2-3+2*δ
  obtain ⟨B,inv⟩ := invert_four (c+δ) δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((four_count_cost 0 pos).and (absorb_removed_mass c pos))
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((loglog_tends.eventually_gt_atTop 0).and
    (((tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)).and
      ((tendsto_log_atTop.comp (tendsto_log_atTop.comp loglog_tends)).eventually_ge_atTop (log 16-3+ε))))
  apply frequently_inf_principal.mpr
  apply frequently_atTop'.mpr
  intro N
  let n := max (max K L) N + 2
  have nK : K≤n := by dsimp [n];omega
  have nL : L≤n := by dsimp [n];omega
  have nN : N<n := by dsimp [n];omega
  have hn : 2≤n := by dsimp [n];omega
  obtain ⟨p,limit,prime,period,count⟩ := progression_prime (Nat.sqrt_lt_self hn)
  have nlt : n<p := by have := (retained_large hn).2;have := prime.pos;omega
  let T := log (log p)
  obtain ⟨tp,big,loglarge⟩ := hL p (nL.trans nlt.le)
  change 0<T at tp
  change max B 1≤log T at big
  change log 16-3+ε≤log (log T) at loglarge
  have lt : 0<log T := zero_lt_one.trans_le ((le_max_right ..).trans big)
  have ceiling : p≤linearCeiling n (witnessBudget n 0) := by
    apply limit.trans (Nat.pow_le_pow_right (by decide) ?_)
    change (2*n+4)^18*orbitDegree n ≤ (2*n+4)^19*orbitDegree n*(witnessBudget n 0+1)
    have grow : (2*n+4)^18 ≤ (2*n+4)^19 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.mul_le_mul_right _ grow).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨cost,absorb⟩ := hK n nK
  have raw := cost p prime.one_lt ceiling
  simp only [Nat.cast_zero,div_zero,add_zero] at raw
  have mp : 0<(tailMass n (Nat.sqrt n):ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0<n) (retained_large hn).2)
  rw [add_assoc (log ((n:ℝ)*(n+1)))] at raw
  have reduced := raw.trans absorb
  have high := inv _ T mp tp ((le_max_left ..).trans big) (by simpa only [add_assoc] using reduced)
  let a := log T-log (log T)+log 16-3+ε
  have final : 4*T≤(tailMass n (Nat.sqrt n):ℝ)*a := high.trans_eq (by dsimp [a,c,δ];rw [log_sixteen];ring)
  have apos : 0≤a := by by_contra! neg;linarith [mul_neg_of_pos_of_neg mp neg]
  have upper : a≤log T := by dsimp [a];linarith only [loglarge]
  have mq : (tailMass n (Nat.sqrt n):ℝ)≤(n:ℝ)*(n+1) := by
    exact_mod_cast (Nat.sub_le _ _ : tailMass n (Nat.sqrt n)≤n*(n+1))
  have scaled := final.trans (mul_le_mul mq upper apos (by positivity))
  refine ⟨p,nN.trans nlt,prime,lt,fun j hj hw ↦ period j hj (index_from_cost lt scaled hw),
    final.trans (mul_le_mul_of_nonneg_right ?_ apos)⟩
  exact_mod_cast (by omega : tailMass n (Nat.sqrt n)≤p-1-((Ico 1 p).image (fun j ↦ j.factorial%p)).card)

#print axioms abundant_schedules
#print axioms abundant_progression_deficit
#print axioms frequently_progression_deficit
end
end Erdos478.PeriodWitness
