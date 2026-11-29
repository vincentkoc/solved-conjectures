import Green33AsymmetricScales

/-! An additive size gap for full two-bases without an exact reflection. -/
namespace Green33AsymmetricGap
open Filter Finset Green33ReflectionRigidity
open scoped Topology Pointwise

noncomputable def threshold : ℝ := (3 + Real.sqrt 41)/8

private theorem root_facts : 1 < threshold ∧ threshold < 2 ∧
    2+3*threshold-4*threshold^2=0 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤41)
  have low : 5<Real.sqrt 41 := by nlinarith [Real.sqrt_nonneg 41]
  have high : Real.sqrt 41<7 := by nlinarith [Real.sqrt_nonneg 41]
  dsimp only [threshold]
  exact ⟨by linarith,by linarith,by nlinarith only [s]⟩

/-- The cutoff is uniform in both the group and the numerical certificate. -/
theorem uniform_cutoff {a : ℝ} (lt : a<threshold) :
    ∃ K : ℕ, ∀ k g u D : ℝ, (K:ℝ)≤k → Bounds k g u D → a*k<g := by
  let c := max a 0
  have small : c<threshold := max_lt lt (by linarith [root_facts.1])
  have cn : 0≤c := le_max_right ..
  by_contra! bad
  choose k g u D large b upper using bad
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono large tendsto_natCast_atTop_atTop
  have poly := polynomial_limit b (fun i => (upper i).trans
    (mul_le_mul_of_nonneg_right (le_max_left a 0) (by linarith [(b i).positive,(b i).labels])))
    cn (small.trans root_facts.2.1) grow
  have positive := mul_pos (sub_pos.mpr small)
    (show 0<4*(threshold+c)-3 by linarith [root_facts.1])
  nlinarith only [poly,positive,root_facts.2.2]

universe v

/-- For each a below (3+√41)/8, every sufficiently large asymmetric full
basis has order strictly less than (k²−ak)/2. -/
theorem asymmetric_order {a : ℝ} (lt : a<threshold) :
    ∃ K : ℕ, ∀ (G : Type v) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ A : Finset G, K≤A.card → A+A=univ →
      (∀ c:G,reflectedPart A c≠A) → a*A.card < gap A := by
  obtain ⟨K,cut⟩ := uniform_cutoff lt
  refine ⟨K,fun G _ _ _ A large full asym => ?_⟩
  obtain ⟨c,b⟩ := finite_certificate A full asym
  exact cut _ _ _ _ (by exact_mod_cast large) b

/-- Every sufficiently large full basis lying below the additive threshold is
exactly invariant under a reflection, with no parity condition on the group. -/
theorem additive_rigidity {δ : ℝ} (lt : δ<threshold/2) :
    ∃ K : ℕ, ∀ (G : Type v) [AddCommGroup G] [DecidableEq G] [Fintype G],
      ∀ A : Finset G, K≤A.card → A+A=univ →
      (A.card:ℝ)-Real.sqrt (2*(Fintype.card G:ℝ)) ≤ δ →
      ∃ c:G, reflectedPart A c=A := by
  let b := max 0 δ
  have bn : 0≤b := le_max_left ..
  have below : 2*b<threshold := by
    have : b<threshold/2 := max_lt (by linarith [root_facts.1]) lt
    linarith
  obtain ⟨K,cut⟩ := uniform_cutoff below
  refine ⟨K,fun G _ _ _ A large full close => ?_⟩
  by_contra! asym
  obtain ⟨c,cert⟩ := finite_certificate A full asym
  have bound := cut _ _ _ _ (by exact_mod_cast large) cert
  let k := (A.card:ℝ)
  let s := Real.sqrt (2*(Fintype.card G:ℝ))
  have sq : s^2=2*(Fintype.card G:ℝ) := Real.sq_sqrt (by positivity)
  have kp : 0≤k := Nat.cast_nonneg _
  have sp : 0≤s := Real.sqrt_nonneg _
  change 2*b*k<k^2-2*(Fintype.card G:ℝ) at bound
  change k-s≤δ at close
  have sk : s≤k := by
    apply nonneg_le_nonneg_of_sq_le_sq kp
    nlinarith only [sq,bound,mul_nonneg bn kp]
  have z := mul_le_mul_of_nonneg_right (close.trans (le_max_right 0 δ)) (add_nonneg kp sp)
  nlinarith only [z,bound,sq,mul_nonneg bn (sub_nonneg.mpr sk)]

/-- A group-independent cutoff in the modulus for cyclic groups, with the
ordinary cover and the literal (unnormalized) label count. -/
theorem cyclic_rigidity {δ : ℝ} (lt : δ<threshold/2) :
    ∀ᶠ q : ℕ+ in atTop, ∀ A : Finset (ZMod q), A+A=univ →
      (A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤δ → ∃ c,reflectedPart A c=A := by
  obtain ⟨K,cut⟩ := additive_rigidity.{0} lt
  filter_upwards [eventually_ge_atTop (Nat.succPNat (K^2+2))] with q hq
  intro A full close
  have order := order_bound A full
  rw [ZMod.card] at order
  have size : K ≤ A.card := by
    by_contra! h
    have z : A.card^2<K^2 := Nat.pow_lt_pow_left h (by decide)
    change K^2+2+1 ≤ q.val at hq
    omega
  apply cut (ZMod q) A size full
  simpa only [ZMod.card] using close

#print axioms uniform_cutoff
#print axioms asymmetric_order
#print axioms additive_rigidity
#print axioms cyclic_rigidity
end Green33AsymmetricGap
