import LychrelDecimalFrequency

/-! Natural density of the inputs that reach a palindrome before a logarithmic digit-length threshold. -/
namespace LychrelNumbers.NineRuns
open Finset Real Filter
open scoped Topology

noncomputable def earlyThrough (c : ℝ) (X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter fun n => Early (horizon c (width n)) n

private theorem decimal_sum (D : ℕ) : ∑ i ∈ range (D+1), (10:ℝ)^i ≤ 2*10^D := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [sum_range_succ,pow_succ]
    linarith [pow_nonneg (by norm_num : (0:ℝ)≤10) D]

private theorem through_bound {c δ : ℝ} (hp : 0≤δ) (K : ℕ)
    (h : ∀ d≥K, ((earlyStarts (horizon c d) d).card:ℝ) ≤ δ*10^d)
    {X : ℕ} (hx : 0<X) : ((earlyThrough c X).card:ℝ) ≤ 10^K+20*δ*X := by
  classical
  let D := width X
  let S := (range (D+1)).filter fun i => K ≤ i
  let f := fun d => earlyStarts (horizon c d) d
  have sub : earlyThrough c X ⊆ range (10^K) ∪ S.biUnion f := by
    intro n hn
    have info : n∈Icc 1 X ∧ Early (horizon c (width n)) n := by
      simpa only [earlyThrough,mem_filter] using hn
    by_cases low : width n < K
    · apply mem_union_left _ (mem_range.mpr ?_)
      exact (Nat.digits_length_le_iff (by decide : 1<10) n).mp low.le
    · apply mem_union_right _
      refine mem_biUnion.mpr ⟨width n,?_,mem_early.mpr ⟨rfl,info.2⟩⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_length_digits_le 10 n X (mem_Icc.mp info.1).2)),by omega⟩
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _))
  rw [card_range] at cnt
  have rc := Nat.cast_le (α:=ℝ).mpr cnt
  push_cast at rc
  have s1 : ∑ d ∈ S, ((f d).card:ℝ) ≤ ∑ d ∈ S, δ*10^d :=
    sum_le_sum fun d hd => h d (mem_filter.mp hd).2
  have s2 := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => K ≤ i) (range (D+1)))
    (fun i _ _ => show 0≤δ*10^i by positivity)
  change ∑ d ∈ S,δ*10^d ≤ _ at s2
  have scale : (10:ℝ)^D ≤ 10*X := by
    have q := Nat.base_pow_length_digits_le' 8 X hx.ne'
    change 10^D≤10*X at q
    exact_mod_cast q
  apply rc.trans
  apply add_le_add_right
  calc
    _ ≤ _ := s1.trans s2
    _ = δ*(∑ i ∈ range (D+1),(10:ℝ)^i) := (mul_sum ..).symm
    _ ≤ δ*(2*10^D) := by gcongr; exact decimal_sum D
    _ ≤ 20*δ*X := by nlinarith [mul_le_mul_of_nonneg_left scale hp]

theorem natural_density {c : ℝ} (hc : 0<c) (limit : c<1/(2*log 10)) :
    Tendsto (fun X : ℕ => ((earlyThrough c X).card:ℝ)/X) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => ha.trans_le (by positivity)
  · intro b hb
    let δ := b/40
    have dp : 0<δ := by dsimp [δ]; positivity
    obtain ⟨K,h⟩ := eventually_atTop.mp ((width_mass_zero hc limit).eventually_lt_const dp)
    have per (d : ℕ) (hd : K≤d) : ((earlyStarts (horizon c d) d).card:ℝ) ≤ δ*10^d :=
      ((div_lt_iff₀ (by positivity)).mp (h d hd)).le
    have vanish : Tendsto (fun X : ℕ => (10:ℝ)^K/(X:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=((10:ℝ)^K))).mul
        (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
    filter_upwards [vanish.eventually_lt_const (half_pos hb),eventually_ge_atTop 1] with X small hx
    have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
    have cnt := through_bound dp.le K per (X:=X) (by omega)
    apply (div_lt_iff₀ xp).mpr
    have hsmall := (div_lt_iff₀ xp).mp small
    dsimp [δ] at cnt
    nlinarith

theorem mem_through {c : ℝ} {X n : ℕ} : n∈earlyThrough c X ↔
    0<n ∧ n≤X ∧ ∃ t ≤ ⌊c*log (width n)⌋₊, IsPalindrome10 (lychrelStep^[t] n) := by
  classical
  change n ∈ (Icc 1 X).filter (fun m => Early (horizon c (width m)) m) ↔ _
  rw [mem_filter,mem_Icc]
  exact and_assoc

#print axioms LychrelNumbers.NineRuns.mem_through
#print axioms LychrelNumbers.NineRuns.natural_density
end LychrelNumbers.NineRuns
