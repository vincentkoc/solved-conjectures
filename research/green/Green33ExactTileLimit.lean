import Green33ExactTileUnmarked
import Green33StrictReduction
import FormalConjectures.GreensOpenProblems.«33»

/-! Excess and limiting density for exact interval rectangles. -/
namespace Green33ExactInterval
open Finset Filter Green33TranslateOverlap Green33TailEnergy
open scoped Topology Pointwise

/-- A positive proportion of exact interval outputs forces quadratic excess.
Here the unordered-pair count includes the diagonal. -/
theorem squared_excess_bound {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (large : 1<N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    (intervalOutputs S).card^2 ≤ 4*S.card^2*(4*sumExcess S+S.card) := by
  let : Fact (1<N) := ⟨large⟩
  have cost := translate_bound S (one_ne_zero : (1:ZMod N)≠0)
  let t := (starts S 1).card
  have tk : t≤S.card := card_filter_le ..
  change t*(t-1)≤4*sumExcess S at cost
  rw [Nat.mul_sub_one] at cost
  have sqt : t^2≤4*sumExcess S+S.card := by rw [sq]; omega
  have cap := Nat.pow_le_pow_left (interval_output_bound S sparse) 2
  calc
    _ ≤ (2*t*S.card)^2 := cap
    _ = 4*S.card^2*t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sqt

/-- At critical size the rectangle rectification threshold holds eventually. -/
theorem eventually_sparse {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (k : ι→ℕ)
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => (k i:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2))) :
    ∀ᶠ i in l, 3*(k i+1)^2≤8*(M i).val+4 := by
  obtain ⟨linear,quad⟩ := card_limits M k grow size
  filter_upwards [linear.eventually_lt_const (show 0<(1:ℝ)/20 by norm_num),
    quad.eventually_lt_const (show (2:ℝ)<21/10 by norm_num),grow.eventually_ge_atTop 10] with i h1 h2 hn
  have n : 0 < (M i:ℝ) := by exact_mod_cast (M i).pos
  have a := (div_lt_iff₀ n).mp h1
  have b := (div_lt_iff₀ n).mp h2
  have ten : 10≤(M i:ℝ) := by exact_mod_cast hn
  have goal : 3*((k i:ℝ)+1)^2≤8*(M i:ℝ)+4 := by nlinarith
  exact_mod_cast goal

/-- Every family of critical size with density-one coverage has a vanishing
fraction of outputs from all exact interval rectangles, even allowing its
two summand subsets to change for every output. -/
theorem vanishing_interval_outputs {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (A : ∀ i,Finset (ZMod (M i)))
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) l (𝓝 1)) :
    Tendsto (fun i => ((intervalOutputs (A i)).card:ℝ)/(M i:ℝ)) l (𝓝 0) := by
  have diff := vanishing_max_difference M A grow size cover
  have zero := (diff.mul size).const_mul 2
  simp only [zero_mul,mul_zero] at zero
  apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _ zero
  filter_upwards [eventually_sparse M (fun i => (A i).card) grow size,grow.eventually_ge_atTop 2] with i sparse big
  let : Fact (1<(M i).val) := ⟨big⟩
  have bound := (interval_output_bound (A i) sparse).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (start_le_difference (A i) 1 one_ne_zero)))
  have cap : ((intervalOutputs (A i)).card:ℝ)≤2*(maxDifference (A i):ℝ)*(A i).card := by exact_mod_cast bound
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  change _ ≤ 2*((_/Real.sqrt (M i))*(_/Real.sqrt (M i)))
  rw [div_mul_div_comm,←sq,Real.sq_sqrt n.le]
  field_simp
  linarith

/-- All direction sets at the same order satisfy the uniform linear bound
with an arbitrarily small coefficient at density one and critical size. -/
theorem uniform_directions {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (A : ∀ i,Finset (ZMod (M i)))
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) l (𝓝 1))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ i in l,∀ D : Finset (ZMod (M i))ˣ,
      ((progressionOutputs (A i) D).card:ℝ)/(M i:ℝ) ≤ ε*D.card := by
  have diff := vanishing_max_difference M A grow size cover
  have coeff := (diff.mul size).const_mul 2
  simp only [zero_mul,mul_zero] at coeff
  filter_upwards [eventually_sparse M (fun i => (A i).card) grow size,
    grow.eventually_ge_atTop 2,coeff.eventually_lt_const ep] with i sparse big small
  intro D
  have cap : ((progressionOutputs (A i) D).card:ℝ)≤2*(A i).card*(D.card*(maxDifference (A i):ℝ)) := by
    exact_mod_cast progression_max_bound (A i) D big sparse
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  change 2*((_/Real.sqrt (M i))*(_/Real.sqrt (M i)))<ε at small
  rw [div_mul_div_comm,←sq,Real.sq_sqrt n.le] at small
  have err : 2*(maxDifference (A i):ℝ)*(A i).card ≤ ε*(M i:ℝ) := by field_simp at small;linarith
  apply (div_le_iff₀ n).mpr
  nlinarith [mul_le_mul_of_nonneg_right err (Nat.cast_nonneg D.card : (0:ℝ)≤D.card)]

/-- At density one and critical size, the uncovered residue fraction is
uniformly the square of the unmarked-label count divided by 2N, up to o(1).
The number of allowed directions may grow without any restriction. -/
theorem uniform_unmarked_law {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (A : ∀ i,Finset (ZMod (M i)))
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) l (𝓝 1))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ i in l,∀ D : Finset (ZMod (M i))ˣ,
      |((progressionOutputs (A i) D).card:ℝ)/(M i:ℝ)+((unmarked (A i) D).card:ℝ)^2/(2*(M i:ℝ))-1|<ε := by
  obtain ⟨lin,quad⟩ := card_limits M (fun i => (A i).card) grow size
  have lower := cover.sub (lin.div_const 2)
  have upper := (quad.add lin).div_const 2
  norm_num at lower upper
  filter_upwards [eventually_sparse M (fun i => (A i).card) grow size,grow.eventually_ge_atTop 2,
    lower.eventually_const_lt (show 1-ε<1 by linarith),
    upper.eventually_lt_const (show 1<1+ε by linarith)] with i sparse large lo hi
  intro D
  let S := A i
  let r := (unmarked S D).card
  let k := S.card
  let H := (progressionOutputs S D).card
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  have cert := unmarked_budget S D large sparse
  have pc (m : ℕ) : (((m+1).choose 2:ℕ):ℝ)=((m:ℝ)^2+m)/2 := by
    rw [Nat.cast_choose_two,Nat.cast_add_one];ring
  have low : ((S+S).card:ℝ)≤H+((r:ℝ)^2+r)/2 := by rw [←pc];exact_mod_cast cert.1
  have high : (H:ℝ)+((r:ℝ)^2+r)/2≤((k:ℝ)^2+k)/2 := by rw [←pc,←pc];exact_mod_cast cert.2
  have rk : r≤k := card_le_card sdiff_subset
  have rk' : (r:ℝ)≤k := by exact_mod_cast rk
  change 1-ε<((S+S).card:ℝ)/(M i:ℝ)-(k:ℝ)/(M i:ℝ)/2 at lo
  change ((k:ℝ)^2/(M i:ℝ)+(k:ℝ)/(M i:ℝ))/2<1+ε at hi
  change |(H:ℝ)/(M i:ℝ)+(r:ℝ)^2/(2*(M i:ℝ))-1|<ε
  apply abs_lt.mpr
  field_simp at lo hi ⊢
  constructor <;> nlinarith

/-- The literal frequent statement keeps the same witness tolerance while
simultaneously bounding the outputs from every finite menu of unit directions. -/
theorem green_iff_sparse_progressions : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ+ in atTop,∃ A : Finset (ZMod N),A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt N-Real.sqrt 2|<ε ∧ ∀ D : Finset (ZMod N)ˣ,
        ((progressionOutputs A D).card:ℝ)/N≤ε*D.card ∧
          |((progressionOutputs A D).card:ℝ)/N+((unmarked A D).card:ℝ)^2/(2*(N:ℝ))-1|<ε := by
  constructor
  · intro g
    have ex (i : ℕ) : ∃ n : ℕ+, i≤n.val ∧ ∃ A : Finset (ZMod n),A+A=univ ∧
        |(A.card:ℝ)/Real.sqrt n-Real.sqrt 2|<1/((i:ℝ)+1) := by
      obtain ⟨n,big,A,full,small⟩ := frequently_atTop.mp (g (1/((i:ℝ)+1)) (by positivity)) (Nat.succPNat i)
      exact ⟨n,(Nat.le_succ i).trans big,A,full,small⟩
    choose M ge A full near using ex
    have grow : Tendsto (fun i => (M i).val) atTop atTop := tendsto_atTop_mono ge tendsto_id
    have size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _ => abs_nonneg _) (fun i => (near i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro i
      rw [full,card_univ,ZMod.card,div_self (by exact_mod_cast (M i).pos.ne')]
    intro ε ep
    apply frequently_atTop.mpr
    intro n
    have certs := (uniform_directions M A grow size cover ep).and (uniform_unmarked_law M A grow size cover ep)
    have both := (certs.and (Metric.tendsto_nhds.mp size ε ep)).and
      (grow.eventually_ge_atTop n.val)
    obtain ⟨i,⟨cert,close⟩,big⟩ := both.exists
    exact ⟨M i,big,A i,full i,by simpa only [Real.dist_eq] using close,fun D => ⟨cert.1 D,cert.2 D⟩⟩
  · intro g ε ep
    apply (g ε ep).mono
    rintro N ⟨A,full,close,_⟩
    exact ⟨A,full,close⟩

#check (Green33.green_33 : Green33StrictReduction.OrdinaryLimit)

#print axioms squared_excess_bound
#print axioms eventually_sparse
#print axioms vanishing_interval_outputs
#print axioms uniform_directions
#print axioms uniform_unmarked_law
#print axioms green_iff_sparse_progressions
end Green33ExactInterval
