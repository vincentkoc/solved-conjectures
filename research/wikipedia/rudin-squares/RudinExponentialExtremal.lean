import RudinEighthRootScale

/-! Uniform strong Rudin extremality over an exponential window of common differences. -/

set_option pp.fullNames true

open Filter RudinsConjecture.ResidueBounds

namespace RudinsConjecture.Agreement

/-- The common-difference cutoff is N raised to a constant times the square root of N. -/
def differenceCutoff (N : ℕ) := N ^ (N.sqrt / 34359738368)

theorem strict_exponential_competitors :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, 0 < q → a.Coprime q → q ≤ differenceCutoff N → q ≠ 24 →
      Q N q a < Q N 24 1 := by
  obtain ⟨C,hC⟩ := polynomial_range_fourth 4
  let K := 32*(C+1)+8
  filter_upwards [strict_polynomial_competitors 2,
      eventually_ge_atTop (K^8),eventually_ge_atTop (34359738368^2 : ℕ)] with N poly hK hs
  let t := eighthRoot N
  obtain ⟨lo,hi⟩ := eighth_scale N
  change t^8 ≤ N at lo
  change N < (t+1)^8 at hi
  have hKN : K ≤ t := by
    by_contra! bad
    exact (Nat.not_le_of_lt hi) ((Nat.pow_le_pow_left bad 8).trans hK)
  have ss : 34359738368 ≤ N.sqrt := Nat.le_sqrt.mpr hs
  have ht : 0 < t := by dsimp only [K] at hKN; omega
  have hn : 1 < N := by omega
  have htN : t ≤ N := (Nat.le_self_pow (by decide : 8≠0) t).trans lo
  have enough : N^2 ≤ (t+1)^16 := by simpa only [←pow_mul] using Nat.pow_le_pow_left hi.le 2
  intro q a hq cop cap exc
  by_cases small : q ≤ N^2
  · exact poly q a hq cop small exc
  have ranges := two_ranges hn (Nat.le_of_not_ge small) cop ht htN enough cap
  apply lt_trans _ (canonical_lower (by omega : 16 ≤ N.sqrt))
  rcases ranges with low | ⟨d,hd,bound,ha,low⟩
  · apply lt_of_le_of_lt low
    norm_num1
    omega
  · exact low.trans_lt (short_fiber_bound (hC N d a (by omega) hd bound ha) hKN)

/-- Eventual strong comparison, with strict inequality for every other difference. -/
theorem exponential_maximum :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, IsNontrivial q a → q ≤ differenceCutoff N →
      Q N q a ≤ Q N 24 1 ∧ (Q N 24 1 ≤ Q N q a → q=24) := by
  filter_upwards [strict_exponential_competitors] with N opt
  intro q a good range
  by_cases eqn : q=24
  · subst q
    exact ⟨difference_twentyfour N a good.2.2.1.symm,fun _ => rfl⟩
  · have h := opt q a good.1 good.2.2.1.symm range eqn
    exact ⟨h.le,fun ge => False.elim (h.not_ge ge)⟩

/-- Failure of the unbounded equality forces every maximizer beyond this exponential cutoff. -/
theorem maximizing_exponential_difference :
    ∀ᶠ N : ℕ in atTop, Q N 24 1 ≠ Qmax N →
      (∃ q a : ℕ, IsNontrivial q a ∧ Q N q a=Qmax N) ∧
      ∀ q a : ℕ, IsNontrivial q a → Q N q a=Qmax N → differenceCutoff N < q := by
  filter_upwards [exponential_maximum,maximizing_difference 0] with N opt attain
  intro mismatch
  refine ⟨(attain mismatch).1,?_⟩
  intro q a good e
  by_contra! cap
  have best : Q N 24 1 ≤ Qmax N := by
    apply le_csSup (a:=Q N 24 1)
    · refine ⟨N,?_⟩
      rintro _ ⟨d,b,_,rfl⟩
      have sub : {i : ℕ | i < N ∧ IsSquare (d*i+b)} ⊆ (Finset.range N : Set ℕ) :=
        fun _ h => Finset.mem_range.mpr h.1
      simpa only [Set.ncard_coe_finset,Finset.card_range] using
        Set.ncard_le_ncard sub (Finset.range N).finite_toSet
    · exact ⟨24,1,isNontrivial_24_1,rfl⟩
  exact mismatch (best.antisymm (e ▸ (opt q a good cap).1))

/-- The real exponential form allows any coefficient strictly below the cutoff constant. -/
theorem logarithmic_maximum (c : ℝ) (hc : c < 1 / 34359738368) :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, IsNontrivial q a →
      Real.log (q:ℝ) ≤ c * Real.sqrt N * Real.log N →
      Q N q a ≤ Q N 24 1 ∧ (Q N 24 1 ≤ Q N q a → q=24) := by
  let D : ℝ := 34359738368
  have eps : 0 < 1/D-c := sub_pos.mpr hc
  obtain ⟨K,hK⟩ := exists_nat_ge (2/(1/D-c))
  filter_upwards [exponential_maximum,eventually_ge_atTop (K^2),eventually_ge_atTop 2] with N opt hN hn
  have root : (K:ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
  have gap := (div_le_iff₀ eps).mp (hK.trans root)
  let s := N.sqrt
  let b := s/34359738368
  have up : Real.sqrt (N:ℝ) < (s:ℝ)+1 :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' N)
  have div_bound : s+1 ≤ 34359738368*(b+1) := by dsimp [b]; omega
  have up' : Real.sqrt (N:ℝ) ≤ D*((b:ℝ)+1) :=
    up.le.trans (by dsimp [D]; exact_mod_cast div_bound)
  have cb : c * Real.sqrt N ≤ (b:ℝ) := by
    dsimp only [D] at gap up'
    linarith
  intro q a good hl
  apply opt q a good
  have hq : (0:ℝ) < q := by exact_mod_cast good.1
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have logpos : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  change q ≤ N^b
  have hb := hl.trans (mul_le_mul_of_nonneg_right cb logpos)
  have re : (q:ℝ) ≤ (N:ℝ)^b := (Real.log_le_log_iff hq (pow_pos npos _)).mp
    (by rw [Real.log_pow]; exact hb)
  exact_mod_cast re

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.strict_exponential_competitors
#print axioms RudinsConjecture.Agreement.exponential_maximum
#print axioms RudinsConjecture.Agreement.maximizing_exponential_difference

#print axioms RudinsConjecture.Agreement.logarithmic_maximum
