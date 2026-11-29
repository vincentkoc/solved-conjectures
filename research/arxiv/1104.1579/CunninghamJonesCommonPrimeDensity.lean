import CunninghamJonesOrderSplitting

/-! Common prime divisors of finitely many multiplicative orders have arbitrarily
large multiplicity in ordinary relative prime density. -/
namespace CunninghamChain.JonesSmoothOrders
open Finset Filter Topology Erdos478.SplittingDensity Erdos478.RootMoments
open scoped Classical
noncomputable section

/-- At least r distinct primes above B divide q−1 and the order of every generator. -/
def manyCommon (a : Finset Nat.Primes) (B r q : ℕ) : Prop :=
  ∃ s : Finset Nat.Primes, r≤s.card ∧ ∀ i∈s, B < i.val ∧ common a i q

private theorem pointwise (a s : Finset Nat.Primes) (B r : ℕ) (hs : ∀ i∈s, B < i.val)
    (hm : 4*(r:ℝ)≤meanSize s) {q : ℕ} (hq : q.Prime) :
    (meanSize s)^2 * event (fun t => ¬manyCommon a B r t) q ≤
      4*(count s q-meanSize s)^2+4*meanSize s*splittingCount a s q := by
  let μ := meanSize s
  let Z := count s q
  let F := splittingCount a s q
  change μ^2*event (fun t => ¬manyCommon a B r t) q≤4*(Z-μ)^2+4*μ*F
  simp only [event]
  change 4*(r:ℝ)≤μ at hm
  have hμ : 0≤μ := by linarith only [hm,Nat.cast_nonneg (α:=ℝ) r]
  have hF : 0≤F := splittingCount_nonneg a s q
  split_ifs with h
  · rw [mul_zero]; positivity
  · rw [mul_one]
    let t := s.filter (fun i => common a i q)
    have ht : t.card<r := by
      by_contra! he
      exact h ⟨t,he,fun i hi => ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
    have hz : Z≤(t.card:ℝ)+F := count_le_common_add_splits a s hq
    have hr : (t.card:ℝ)<r := by exact_mod_cast ht
    by_cases low : 2*Z≤μ
    · have hprod := mul_nonneg (sub_nonneg.mpr low) (show 0≤3*μ-2*Z by linarith)
      nlinarith only [hprod,mul_nonneg hμ hF]
    · have high : 0≤4*F-μ := by linarith only [hz,hr,hm,not_le.mp low]
      nlinarith only [mul_nonneg hμ high,sq_nonneg (Z-μ)]

/-- The exceptional prime average tends to zero for every fixed number of
required common prime divisors and every fixed lower cutoff. -/
theorem common_failure_mean (A : PrimeAverage) (a : Finset Nat.Primes) (B r : ℕ) :
    Tendsto (fun X => A.avg X (event (fun q => ¬manyCommon a B r q))) atTop (𝓝 0) := by
  let H := event (fun q => ¬manyCommon a B r q)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun X => hc.trans_le <| by
      have h := A.mono X (a:=0) (b:=H) fun q _ => by
        simp only [Pi.zero_apply,H,event]; split_ifs <;> norm_num
      simpa only [map_zero,H] using h
  · intro ε hε
    obtain ⟨T,hT⟩ := exists_nat_gt (max (B:ℝ) (16*(a.card:ℝ)/ε))
    have hTB : (B:ℝ)<T := (le_max_left ..).trans_lt hT
    have hT0 : 0<T := by exact_mod_cast lt_of_le_of_lt (Nat.cast_nonneg (α:=ℝ) B) hTB
    have eT : 16*(a.card:ℝ)<ε*T := by
      have := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hT)
      linarith
    obtain ⟨s,hs,hμ⟩ := large_test_family T (max (16/ε) (4*(r:ℝ)))
    let μ := meanSize s
    have hμr : 4*(r:ℝ)≤μ := ((le_max_right ..).trans_lt hμ).le
    have eμ := (div_lt_iff₀ hε).mp ((le_max_left ..).trans_lt hμ)
    change 16<μ*ε at eμ
    have μpos : 0<μ := by nlinarith only [eμ,hε,hμr,Nat.cast_nonneg (α:=ℝ) r]
    have Tpos : 0<(T:ℝ) := by exact_mod_cast hT0
    have tbound : 16*((a.card:ℝ)/T)<ε := by
      rw [←mul_div_assoc]; exact (div_lt_iff₀ Tpos).mpr eT
    have m := mass_le a s hT0 (fun i hi => (hs i hi).le)
    change splittingMass a s ≤ ((a.card:ℝ)/T)*μ at m
    have v : variance s≤μ := variance_le s
    have bound : 4*variance s+4*μ*splittingMass a s < ε*μ^2 := by
      nlinarith only [v,mul_le_mul_of_nonneg_left m μpos.le,
        mul_lt_mul_of_pos_right tbound (sq_pos_of_pos μpos),
        mul_lt_mul_of_pos_right eμ μpos,mul_pos hε (sq_pos_of_pos μpos)]
    have lim := ((count_variance A s).const_mul 4).add ((splitting_mean A a s).const_mul (4*μ))
    filter_upwards [lim.eventually_lt_const bound] with X hX
    have h := A.mono X (a:=μ^2 • H)
      (b:=(4:ℝ) • (fun q => (count s q-μ)^2)+(4*μ) • splittingCount a s) (fun q hq => by
      exact pointwise a s B r (fun i hi => (by exact_mod_cast hTB : B<T).trans (hs i hi)) hμr hq)
    simp only [map_add,map_smul,smul_eq_mul] at h
    have he : μ^2*A.avg X H<ε*μ^2 := h.trans_lt hX
    change A.avg X H<ε
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos μpos)).mp (by simpa only [mul_comm ε] using he)

#print axioms common_failure_mean

end
end CunninghamChain.JonesSmoothOrders
