import Green51SmallThinningProbability

/-! # The two scales governing negligible subsample sumsets -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def floor_failures (n s t : ℕ) (ε : ℝ) := slice n s \ small_thinnings n s t ε

theorem fraction_complement {n s : ℕ} (room : s≤2^n) (t : ℕ) (ε : ℝ) :
    ((floor_failures n s t ε).card:ℝ)/((2^n).choose s:ℝ)+((small_thinnings n s t ε).card:ℝ)/((2^n).choose s:ℝ)=1 := by
  have eq := card_sdiff_add_card_eq_card (show small_thinnings n s t ε⊆slice n s from filter_subset ..)
  have size : (slice n s).card=(2^n).choose s := by simp [Green51UniformSliceSpectrum.slice,Cube,Fintype.card_pi]
  rw [size] at eq
  rw [←add_div,←Nat.cast_add]
  change (((slice n s\small_thinnings n s t ε).card+(small_thinnings n s t ε).card:ℕ):ℝ)/_ = _
  rw [eq,div_self (by exact_mod_cast (Nat.choose_pos room).ne')]

theorem bounded_supply_probability {n s t : ℕ} (room : s≤2^n) (large : 4≤ s) {δ ε : ℝ} (dp : 0<δ) (ep : 0≤ε)
    (pt : 0<t) (mass : δ*(2:ℝ)^n≤(t:ℝ)^2) (share : δ*s≤t) :
    δ^4*(((small_thinnings n s t ε).card:ℝ)/((2^n).choose s:ℝ)) ≤ ε*(3*δ+1) := by
  let N := (2:ℝ)^n
  let prob := ((small_thinnings n s t ε).card:ℝ)/((2^n).choose s:ℝ)
  have tail := small_thinning_tail t room large ep
  change prob*(t:ℝ)^4 ≤ ε*(3*N*s^2+(s:ℝ)^4) at tail
  have square := pow_le_pow_left₀ (show 0≤δ*s by positivity) share 2
  have four := pow_le_pow_left₀ (show 0≤δ*s by positivity) share 4
  have three := mul_le_mul mass square (by positivity) (by positivity)
  change δ*N*(δ*s)^2≤(t:ℝ)^2*(t:ℝ)^2 at three
  have coeff : δ^4*(3*N*s^2+(s:ℝ)^4)≤(3*δ+1)*(t:ℝ)^4 := by
    nlinarith only [four,mul_le_mul_of_nonneg_left three dp.le]
  apply (mul_le_mul_iff_of_pos_right (show 0<(t:ℝ)^4 by positivity)).mp
  change (δ^4*prob)*(t:ℝ)^4≤_
  nlinarith only [mul_le_mul_of_nonneg_left tail (pow_nonneg dp.le 4),mul_le_mul_of_nonneg_left coeff ep]

theorem uniform_small {n r s t : ℕ} (rn : r≤n) (ts : t≤ s) {ε : ℝ} (ep : 0<ε)
    (choice : 1/(2:ℝ)^r≤ε) (small : (t:ℝ)^2/(2:ℝ)^n≤ε ∨ 2^r*t≤ s) :
    floor_failures n s t ε=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro P h
  obtain ⟨mem,bad⟩ := mem_sdiff.mp h
  have sz := (mem_powersetCard.mp mem).2
  apply bad
  refine mem_filter.mpr ⟨mem,?_⟩
  obtain tight|enough := small
  · obtain ⟨B,inc,bt⟩ := exists_subset_card_eq (ts.trans_eq sz.symm)
    refine ⟨B,inc,bt,?_⟩
    have bound : (B+B).card≤B.card*B.card := Finset.card_add_le
    rw [bt,←sq] at bound
    exact (div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)).trans tight
  · obtain ⟨B,inc,bt,low⟩ := dilute_cell rn P sz enough
    refine ⟨B,inc,bt,?_⟩
    have ratio : (2:ℝ)^(n-r)/(2:ℝ)^n=1/(2:ℝ)^r := by
      conv_lhs => rhs;rw [←Nat.sub_add_cancel rn,pow_add]
      field_simp
    exact (div_le_div_of_nonneg_right (by exact_mod_cast low : ((B+B).card:ℝ)≤(2:ℝ)^(n-r)) (by positivity)).trans (ratio ▸ choice)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.floor_failures
#print axioms Green51ThinnedSumsetInterval.fraction_complement
#print axioms Green51ThinnedSumsetInterval.bounded_supply_probability
#print axioms Green51ThinnedSumsetInterval.uniform_small
