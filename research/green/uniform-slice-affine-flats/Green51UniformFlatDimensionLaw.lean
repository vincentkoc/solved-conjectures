import Green51DyadicUniformFlatLaws

/-! # The typical largest flat in doubles of uniformly sampled square-root sets -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise

theorem all_dimensions : ∀ᶠ n : ℕ in atTop, failure_fraction n (2^((n+1)/2)) ≤
    2*((2:ℝ)^(n*(slice_cut n/8)+n/2))⁻¹ := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (dyadic_joint 0 (by decide))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (dyadic_joint 1 (by decide))
  filter_upwards [eventually_ge_atTop (2*(max a b+1))] with n hn
  have aa := le_max_left a b
  have bb := le_max_right a b
  by_cases p : n%2=0
  · have h := ha (n/2) (by omega)
    have dim : 2*(n/2)+0=n := by omega
    have size : n/2+0=(n+1)/2 := by omega
    simpa only [dim,size] using h
  · have h := hb (n/2) (by omega)
    have dim : 2*(n/2)+1=n := by omega
    have size : n/2+1=(n+1)/2 := by omega
    simpa only [dim,size] using h

theorem exception_probability : Tendsto (fun n : ℕ => failure_fraction n (2^((n+1)/2))) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => n*(slice_cut n/8)+n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have expg : Tendsto (fun n : ℕ => (2:ℝ)^(n*(slice_cut n/8)+n/2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp grow
  have vanish := (tendsto_inv_atTop_zero.comp expg).const_mul (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using vanish) _ all_dimensions
  exact Eventually.of_forall fun n => by unfold failure_fraction;positivity

noncomputable def normalized_failures (n s : ℕ) (ε : ℝ) :=
  ((univ : Finset (Cube n)).powersetCard s).filter fun B => ε ≤ |(flat_dim B:ℝ)/(Nat.log 2 n:ℝ)-1|

theorem normalized_transfer {ε : ℝ} (ep : 0<ε) : ∀ᶠ n : ℕ in atTop, ∀ s,
    normalized_failures n s ε ⊆ flat_failures n s := by
  have rate := Green51BirthdayFlatBound.secondary_ratio.eventually_lt_const ep
  filter_upwards [rate,Green51BirthdayFlatBound.log_grows.eventually_ge_atTop 1] with n h hp
  intro s B hB
  obtain ⟨mem,bad⟩ := mem_filter.mp hB
  by_contra outside
  have lims := Finset.notMem_union.mp outside
  have upper : flat_dim B ≤ slice_cut n := by
    by_contra! g
    exact lims.1 (mem_filter.mpr ⟨mem,g⟩)
  have lower : Nat.log 2 n ≤ flat_dim B+3 := by
    by_contra! g
    exact lims.2 (mem_filter.mpr ⟨mem,by omega⟩)
  have up : (flat_dim B:ℝ) ≤ (Nat.log 2 n:ℝ)+(Nat.log 2 (Nat.log 2 n+1):ℝ)+15 := by
    unfold slice_cut Green51RectangularGraphFlats.block_dim Green51SparseFlatMatchings.cut_dim at upper
    exact_mod_cast (by omega : flat_dim B ≤ Nat.log 2 n+Nat.log 2 (Nat.log 2 n+1)+15)
  have low : (Nat.log 2 n:ℝ) ≤ (flat_dim B:ℝ)+3 := by exact_mod_cast lower
  have p : 0<(Nat.log 2 n:ℝ) := by exact_mod_cast (by omega : 0<Nat.log 2 n)
  have h' := (div_lt_iff₀ p).mp h
  have non : 0 ≤ (Nat.log 2 (Nat.log 2 n+1):ℝ) := by positivity
  apply (not_lt_of_ge bad)
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ p];nlinarith only [low,h',non]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ p];nlinarith only [up,h',non]

theorem original {ε : ℝ} (ep : 0<ε) : Tendsto (fun n : ℕ =>
    ((normalized_failures n (2^((n+1)/2)) ε).card:ℝ)/((2^n).choose (2^((n+1)/2)):ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exception_probability _ _
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [normalized_transfer ep] with n h
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (h (2^((n+1)/2)))) (by positivity)

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.all_dimensions
#print axioms Green51UniformSliceFlatLaw.exception_probability
#print axioms Green51UniformSliceFlatLaw.normalized_failures
#print axioms Green51UniformSliceFlatLaw.normalized_transfer
#print axioms Green51UniformSliceFlatLaw.original
