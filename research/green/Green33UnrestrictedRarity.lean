import Green33CoverCountingParameters

/-! Superexponential rarity of near-full sumsets at the counting threshold. -/
open Filter
open scoped Topology
namespace Green33CoverCounting
variable {ι : Type*} {l : Filter ι}

private theorem polynomial_absorbed (k : ι→ℕ) (grow : Tendsto k l atTop) (t : ℕ) :
    ∀ᶠ i in l,(k i)^(2*t) ≤ 2^(k i) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (2*t) (by norm_num : (1:ℝ)<2)).comp grow
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i hi
  have d : (k i:ℝ)^(2*t)/(2:ℝ)^(k i)<1 := hi
  have z := (div_lt_iff₀ (by positivity : 0<(2:ℝ)^(k i))).mp d
  exact_mod_cast (show (k i:ℝ)^(2*t) ≤ (2:ℝ)^(k i) by linarith)

/-- For all growing finite abelian groups, a uniform k-subset at the critical
size has a vanishingly small chance of covering all but a sublinear allowance.
The bound holds for every fixed positive base a, however small. -/
theorem fraction_le_any_power (G : ι→Type*) [∀ i,AddCommGroup (G i)] [∀ i,Fintype (G i)]
    [∀ i,DecidableEq (G i)] (n : ι→ℕ+) (order : ∀ i,Fintype.card (G i)=(n i).val)
    (k h : ι→ℕ) (grow : Tendsto (fun i => (n i).val) l atTop)
    (critical : Tendsto (fun i => (k i:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (allowance : Tendsto (fun i => (h i:ℝ)/(n i:ℝ)) l (𝓝 0)) :
    ∀ a : ℝ, 0<a → ∀ᶠ i in l, fraction (G i) (k i) (h i) ≤ a^(k i) := by
  intro a ap
  obtain ⟨kg,limits,price⟩ := counting_parameters n k h grow critical allowance
  obtain ⟨b,large⟩ := exists_nat_gt (max (8/a) 2)
  have bs : 2≤b := by exact_mod_cast (le_max_right (8/a) 2).trans large.le
  have bpos : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have ab : (8:ℝ)≤a*b := by
    have := (div_lt_iff₀ ap).mp ((le_max_left _ _).trans_lt large)
    linarith
  have theta := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(15/16:ℝ)) (by norm_num : (15/16:ℝ)<1)
  obtain ⟨t,ht⟩ := (theta.eventually_lt_const (by positivity : (0:ℝ)<1/((b^8:ℕ):ℝ))).exists
  filter_upwards [limits,kg.eventually (eventually_ge_atTop 4),(price t).eventually_lt_const ht,
    polynomial_absorbed k kg t] with i cond kb fit power
  obtain ⟨sp,nk,dense⟩ := cond
  let N := (n i).val
  let j := k i
  have bound := relative_count (G i) j t b (h i) kb bs ((order i) ▸ sp) ((order i) ▸ dense) ((order i) ▸ fit.le)
  rw [order i] at bound
  have p : N^t≤2^j := (Nat.pow_le_pow_left nk t).trans (by simpa [pow_mul] using power)
  have fin : (eligible (G i) j (h i)).card*b^j ≤ N.choose j*8^j := by
    apply bound.trans
    apply Nat.mul_le_mul_left
    calc
      _ ≤ 2^j*4^j := Nat.mul_le_mul_right _ p
      _ = 8^j := by rw [←mul_pow]; norm_num
  have den : 0<((N.choose j:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos (show j≤N by dsimp [j,N];omega)
  have cast : ((eligible (G i) j (h i)).card:ℝ)*(b:ℝ)^j ≤ (N.choose j:ℝ)*(8:ℝ)^j := by exact_mod_cast fin
  unfold fraction
  rw [order i]
  change ((eligible (G i) j (h i)).card:ℝ)/(N.choose j:ℝ) ≤ a^j
  apply (div_le_iff₀ den).mpr
  apply (le_of_mul_le_mul_right (a:=(b:ℝ)^j) _ (pow_pos bpos j))
  calc
    _ ≤ _ := cast
    _ ≤ (N.choose j:ℝ)*(a*b)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ab j) den.le
    _ = _ := by rw [mul_pow]; ring

/-- At arbitrary growing cyclic orders, near-full coverage beats every fixed
exponential upper bound in the number of input points. -/
theorem cyclic_rarity (n : ι→ℕ+) (k h : ι→ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (critical : Tendsto (fun i => (k i:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (allowance : Tendsto (fun i => (h i:ℝ)/(n i:ℝ)) l (𝓝 0)) (c : ℝ) :
    ∀ᶠ i in l, fraction (ZMod (n i)) (k i) (h i) ≤ Real.exp (-c*(k i:ℝ)) := by
  have rare := fraction_le_any_power (fun i => ZMod (n i)) n (fun i => ZMod.card _) k h grow critical allowance
    (Real.exp (-c)) (Real.exp_pos _)
  simpa only [Real.exp_nat_mul, mul_comm (-c), ← Real.exp_nat_mul] using rare

#print axioms fraction_le_any_power
#print axioms cyclic_rarity
end Green33CoverCounting
