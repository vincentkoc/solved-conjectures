import Green33UnrestrictedRarity
import Green33MaximalOrders

/-! All-budget extremal cyclic orders and the number of their near-covering sets. -/
open Filter Finset Green33MaximalOrders Green33StrictReduction
open scoped Topology Pointwise
namespace Green33CoverCounting

/-- At budgets below the domain of the extremal order, use modulus one. -/
noncomputable def extremalModulus (k : ℕ) : ℕ+ :=
  ⟨max 1 (grahamSloaneOrder false k),lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)⟩

private theorem order_ge {k : ℕ} (hk : 3≤k) : k ≤ grahamSloaneOrder false k := by
  let n : ℕ+ := ⟨k,by omega⟩
  rw [exact_eq_budget hk]
  apply le_maxOrder (N:=n) (A:=(univ : Finset (ZMod n))) (by rw [card_univ,ZMod.card]; rfl)
  apply covers_false_iff.mpr
  apply eq_univ_of_forall
  intro x
  exact mem_add.mpr ⟨0,mem_univ _,x,mem_univ _,zero_add x⟩

private theorem extremal_eq {k : ℕ} (hk : 3≤k) : (extremalModulus k).val=grahamSloaneOrder false k :=
  max_eq_right (by have := order_ge hk;omega)

private theorem extremal_seed {k : ℕ} (hk : 3≤k) :
    ∃ A : Finset (ZMod (extremalModulus k)), A.card=k ∧ A+A=univ := by
  classical
  let M := grahamSloaneOrder false k
  have spec : M=0 ∨ ∃ n : ℕ+, n.val=M ∧ ∃ A : Finset (ZMod n), A.card=k ∧ 0∈A ∧ Covers false A := by
    let P (m : ℕ) := m=0 ∨ ∃ n : ℕ+, n.val=m ∧ ∃ A : Finset (ZMod n), A.card=k ∧ 0∈A ∧ Covers false A
    let : DecidablePred P := fun x => Classical.propDecidable (P x)
    change P (Nat.findGreatest P (k^2))
    exact Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from Or.inl rfl)
  rcases spec with hz|⟨n,he,A,sz,_,cover⟩
  · have := order_ge hk
    change grahamSloaneOrder false k=0 at hz
    omega
  · have ne : n=extremalModulus k := Subtype.ext (he.trans (extremal_eq hk).symm)
    subst n
    exact ⟨A,sz,covers_false_iff.mp cover⟩

private theorem fraction_positive_iff {n : ℕ+} (k : ℕ) :
    0<fraction (ZMod n) k 0 ↔ ∃ A : Finset (ZMod n),A.card=k ∧ A+A=univ := by
  classical
  constructor
  · intro h
    have existsA : (eligible (ZMod n) k 0).Nonempty := by
      by_contra! none
      simp [fraction,none] at h
    obtain ⟨A,good⟩ := existsA
    obtain ⟨mem,zero⟩ := mem_filter.mp good
    refine ⟨A,(mem_powersetCard.mp mem).2,?_⟩
    have no : (A+A)ᶜ=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
    apply eq_univ_of_forall
    intro x
    by_contra hx
    have inside : x∈(A+A)ᶜ := mem_compl.mpr hx
    simp [no] at inside
  · rintro ⟨A,sz,cover⟩
    have good : A∈eligible (ZMod n) k 0 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,by simp [cover]⟩
    have kn : k≤Fintype.card (ZMod n) := sz ▸ card_le_univ A
    exact div_pos (by exact_mod_cast card_pos.mpr ⟨A,good⟩) (by exact_mod_cast Nat.choose_pos kn)

private theorem moduli_grow : Tendsto (fun k => (extremalModulus k).val) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 3] with k hk
  exact (extremal_eq hk).symm ▸ order_ge hk

/-- At the ordinary Graham–Sloane maximal order, existence of exact bases
of every budget k ≥ 3 is automatic. Green's question is equivalent to critical
size along this specific sequence, on which all sublinear-hole events are rare. -/
theorem green_iff_extremal_rarity : OrdinaryLimit ↔
    Tendsto (fun k : ℕ => (k:ℝ)/Real.sqrt (extremalModulus k)) atTop (𝓝 (Real.sqrt 2)) ∧
    (∀ k≥3, 0<fraction (ZMod (extremalModulus k)) k 0) ∧
    ∀ h : ℕ→ℕ, Tendsto (fun k => (h k:ℝ)/(extremalModulus k:ℝ)) atTop (𝓝 0) →
      ∀ c : ℝ, ∀ᶠ k : ℕ in atTop, fraction (ZMod (extremalModulus k)) k (h k) ≤ Real.exp (-c*(k:ℝ)) := by
  constructor
  · intro green
    have lim := graham_sloane_limits false
    rw [green_iff_orderConstant.mp green] at lim
    have fixed : Tendsto (fun k:ℕ => (extremalModulus k:ℝ)/(k:ℝ)^2) atTop (𝓝 (1/2:ℝ)) := by
      apply lim.congr'
      filter_upwards [eventually_ge_atTop 3] with k hk
      rw [extremal_eq hk]
    have crit : Tendsto (fun k : ℕ => (k:ℝ)/Real.sqrt (extremalModulus k)) atTop (𝓝 (Real.sqrt 2)) := by
      have flip := fixed.sqrt.inv₀ (by positivity)
      simpa only [Real.sqrt_div (by positivity : (0:ℝ)≤(_ : ℕ+)),Real.sqrt_div (by norm_num : (0:ℝ)≤1),
        Real.sqrt_sq (Nat.cast_nonneg _),inv_div,Real.sqrt_one,div_one] using flip
    exact ⟨crit,fun k hk => (fraction_positive_iff k).mpr (extremal_seed hk),fun h loss c =>
      cyclic_rarity extremalModulus id h moduli_grow crit loss c⟩
  · rintro ⟨crit,full,_⟩ ε ep
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k,⟨hk,far⟩,near⟩ := (((eventually_ge_atTop 3).and (moduli_grow.eventually (eventually_ge_atTop N.val))).and
      (Metric.tendsto_nhds.mp crit ε ep)).exists
    obtain ⟨A,sz,cover⟩ := (fraction_positive_iff k).mp (full k hk)
    refine ⟨extremalModulus k,far,A,cover,?_⟩
    rw [sz]
    rw [Real.dist_eq] at near
    exact near

#print axioms green_iff_extremal_rarity
end Green33CoverCounting
