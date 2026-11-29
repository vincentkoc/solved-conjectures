import CunninghamSeriesOrderExpansion

/-! Removing the fractional weight from the exceptional-order sum costs a
dyadic rescaling and a prime interval of vanishing reciprocal mass. -/
namespace CunninghamChain.SeriesDeficit
open Filter Finset Real
open scoped Topology

noncomputable def exceptionalPrimes (k : ℕ) : Finset ℕ := ((k^2).primesLE \ k.primesLE).filter
  fun p => orderOf (2:ZMod p)<k

noncomputable def exceptionalMass (k : ℕ) : ℝ := ∑ p∈exceptionalPrimes k,(p:ℝ)⁻¹

private theorem band_mem {k p : ℕ} :
    p∈(k^2).primesLE \ k.primesLE ↔ p.Prime ∧ k<p ∧ p≤k^2 := by
  constructor
  · intro h
    obtain ⟨hi,no⟩ := Finset.mem_sdiff.mp h
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hi
    exact ⟨prime,lt_of_not_ge (fun lo => no (Nat.mem_primesLE.mpr ⟨lo,prime⟩)),le⟩
  · rintro ⟨prime,lo,hi⟩
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,prime⟩,
      fun h => lo.not_ge (Nat.le_of_mem_primesLE h)⟩

private theorem nonneg_linear {k p : ℕ} (hk : 2≤k) (hp : p.Prime) : 0≤linear k p :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast (roots_bounds hk hp).2)) (by positivity)

private theorem pos_order_form {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (lo : k<p) :
    rootCount k p=min k (orderOf (2:ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  exact chainForms_omega_odd _ _ (by omega)

theorem deficit_le_mass {k : ℕ} (hk : 2≤k) :
    0≤deficit k/k ∧ deficit k/k≤exceptionalMass k := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  constructor
  · exact div_nonneg (sum_nonneg (fun p hp => nonneg_linear hk (band_mem.mp hp).1)) kp.le
  rw [div_le_iff₀ kp,exceptionalMass,sum_mul,exceptionalPrimes,sum_filter,deficit]
  apply sum_le_sum
  intro p hp
  obtain ⟨prime,lo,hi⟩ := band_mem.mp hp
  rw [linear,pos_order_form hk prime lo]
  split_ifs with exc
  · rw [mul_comm,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_self _ (by positivity)
  · simp [min_eq_left (not_lt.mp exc)]

theorem mass_le_doubled {k : ℕ} (hk : 2≤k) :
    exceptionalMass k≤((2*k).primeCounting:ℝ)/k+2*(deficit (2*k)/(2*k)) := by
  let E := exceptionalPrimes k
  let J := E.filter fun p => p≤2*k
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have get {p : ℕ} (he : p∈E) : p.Prime ∧ k<p ∧ p≤k^2 ∧ orderOf (2:ZMod p)<k := by
    obtain ⟨h,e⟩ := mem_filter.mp he
    obtain ⟨prime,lo,hi⟩ := band_mem.mp h
    exact ⟨prime,lo,hi,e⟩
  have js : J⊆E := filter_subset ..
  have jc : (J.card:ℝ)≤(2*k).primeCounting := by
    exact_mod_cast (card_le_card (show J⊆(2*k).primesLE from fun p hp =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(get (mem_filter.mp hp).1).1⟩)).trans_eq
      (Nat.primesLE_card_eq_primeCounting _)
  have jcap : ∑ p∈J,(p:ℝ)⁻¹≤((2*k).primeCounting:ℝ)/k := calc
    _ ≤ ∑ _p∈J,(k:ℝ)⁻¹ := sum_le_sum fun p hp => inv_anti₀ kp
      (by exact_mod_cast (get (mem_filter.mp hp).1).2.1.le)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv];exact div_le_div_of_nonneg_right jc kp.le
  have outer {p : ℕ} (he : p∈E \ J) : 2*k<p := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp he
    exact lt_of_not_ge fun le => no (mem_filter.mpr ⟨yes,le⟩)
  have sub : E \ J⊆((2*k)^2).primesLE \ (2*k).primesLE := by
    intro p hp
    obtain ⟨prime,lo,hi,_⟩ := get (mem_sdiff.mp hp).1
    exact band_mem.mpr ⟨prime,outer hp,by nlinarith⟩
  have cap (p : ℕ) (he : p∈E \ J) : (k:ℝ)*(p:ℝ)⁻¹≤linear (2*k) p := by
    obtain ⟨prime,lo,hi,exc⟩ := get (mem_sdiff.mp he).1
    rw [linear,pos_order_form (by omega) prime (outer he),min_eq_right (by omega),←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    have hh : (orderOf (2:ZMod p):ℝ)≤k := by exact_mod_cast exc.le
    linarith
  have g := (sum_le_sum cap).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun p hp _ => nonneg_linear (by omega) (band_mem.mp hp).1))
  rw [←mul_sum] at g
  have dcap : ∑ p∈E \ J,(p:ℝ)⁻¹≤deficit (2*k)/k := (le_div_iff₀ kp).mpr (by simpa [mul_comm,deficit] using g)
  change (∑ p∈E,(p:ℝ)⁻¹)≤_
  rw [←sum_sdiff js,show 2*(deficit (2*k)/(2*k))=deficit (2*k)/k by field_simp]
  linarith

/-- Vanishing normalized order deficit is equivalent to vanishing reciprocal
mass for *all* primes of order below k in the full power band. -/
theorem vanishing_iff :
    Tendsto (fun k : ℕ => deficit k/k) atTop (𝓝 0) ↔ Tendsto exceptionalMass atTop (𝓝 0) := by
  constructor
  · intro hd
    have twice : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ => show k≤2*k by omega) tendsto_id
    have h := (scaled_count (L:=2) (by decide)).add ((hd.comp twice).const_mul 2)
    simp only [mul_zero,zero_add] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity) ?_ h
    filter_upwards [eventually_ge_atTop 2] with k hk
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Function.comp_apply] using mass_le_doubled hk
  · intro hm
    exact squeeze_zero' ((eventually_ge_atTop 2).mono fun _ hk => (deficit_le_mass hk).1)
      ((eventually_ge_atTop 2).mono fun _ hk => (deficit_le_mass hk).2) hm

#print axioms deficit_le_mass
#print axioms mass_le_doubled
#print axioms vanishing_iff
end CunninghamChain.SeriesDeficit
