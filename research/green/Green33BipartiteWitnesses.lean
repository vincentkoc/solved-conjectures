import Green33BipartiteCritical

/-! A uniform difference-moment condition on the witnesses in the pinned open problem. -/
namespace Green33BipartiteEnergy
open Finset Filter Green33Multiplicity Green33TailEnergy
open scoped Pointwise Topology

/-- For each fixed cap and tolerance, the original Green witnesses may be required
to satisfy the moment estimate simultaneously for every qualifying partition. -/
theorem pinned_iff :
    (∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ↔
    ∀ ε : ℝ, 0<ε → ∀ M : ℕ, ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε ∧ ∀ I J : Finset (ZMod q),
        I∪J=A → Disjoint I J → (∀ t,reps I t≤M) → (∀ t,reps J t≤M) →
        (variance A+discrepancy I J)/(q:ℝ)<ε := by
  constructor
  · intro H ε ep M
    have W (n : ℕ) : ∃ q : ℕ+, n≤q.val ∧ ∃ A : Finset (ZMod q), A+A=univ ∧
        |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<1/((n:ℝ)+1) := by
      obtain ⟨q,ord,A,full,sz⟩ := frequently_atTop.mp
        (H (1/((n:ℝ)+1)) (by positivity)) (Nat.succPNat n)
      exact ⟨q,(Nat.le_succ n).trans ord,A,full,sz⟩
    choose N large A full near using W
    have grow := tendsto_atTop_mono large tendsto_id
    have close : Tendsto (fun n => ((A n).card:ℝ)/Real.sqrt (N n)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _ => abs_nonneg _)
        (fun i => (near i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have holes : Tendsto (fun n => ((univ\(A n+A n)).card:ℝ)/(N n:ℝ)) atTop (𝓝 0) := by simp [full]
    have upper := (((card_limits N (fun i => (A i).card) grow close).1.const_mul 7).add
      ((critical_excess A grow close holes).const_mul (4*(M:ℝ))))
    simp only [mul_zero,add_zero] at upper
    apply frequently_atTop.mpr
    intro b
    obtain ⟨i,ord,fit,ok⟩ := ((grow.eventually (eventually_ge_atTop b.val)).and
      ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ep).and (upper.eventually_lt_const ep))).exists
    refine ⟨N i,ord,A i,full i,(near i).trans fit,?_⟩
    intro I J parts dis ci cj
    have cap := certificate I J dis M ci cj
    dsimp only at cap
    simp [parts,full] at cap
    apply lt_of_le_of_lt _ ok
    simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right cap
      (show 0≤(N i:ℝ) by positivity)
  · intro H ε ep
    exact (H ε ep 0).mono fun q ⟨A,full,sz,_⟩ => ⟨A,full,sz⟩

#print axioms pinned_iff
end Green33BipartiteEnergy
