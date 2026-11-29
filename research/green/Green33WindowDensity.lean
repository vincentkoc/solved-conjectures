import Green33WindowOutputEquality
import Green33ExactTileUnmarked
import Green33StrictReduction
import FormalConjectures.GreensOpenProblems.«33»

/-! Finite and frequent bounds for a cluster of missing sites in a cyclic interval. -/
namespace Green33WindowTiles
open Finset Filter Green33TranslateOverlap Green33TailEnergy Green33ExactInterval
open scoped Topology Pointwise
variable {N : ℕ} [NeZero N]

/-- The exact output set gives a uniform estimate in terms of the actual
largest nonzero translation overlap of the ambient labels. -/
theorem window_max_bound (S : Finset (ZMod N)) (W : ℕ) (sparse : 3*(S.card+1)^2+16*W≤8*N+4) :
    (windowOutputs S W).card≤2*(W+1)*maxDifference S*S.card := by
  let I := Icc 1 (min (W+1) (N-1))
  let t := maxDifference S
  have each (j : ℕ) (hj : j∈I) : (stepEndpoints S (j:ZMod N)).card≤2*t := by
    obtain ⟨pos,small⟩ := mem_Icc.mp hj
    have jn : j<N := by have := small.trans (min_le_right ..); omega
    have ne : (j:ZMod N)≠0 := by
      intro eq
      have val := congrArg ZMod.val eq
      simp [ZMod.val_natCast_of_lt jn] at val
      omega
    have bound := start_le_difference S (j:ZMod N) ne
    apply (card_union_le _ _).trans
    have sm : ((starts S (j:ZMod N)).image (·+(j:ZMod N))).card≤(starts S (j:ZMod N)).card := card_image_le
    change (starts S _).card≤t at bound
    omega
  have sum := (card_biUnion_le (s:=I) (t:=fun j => stepEndpoints S (j:ZMod N))).trans (sum_le_sum each)
  have width : I.card≤W+1 := by dsimp only [I];rw [Nat.card_Icc];omega
  rw [sum_const,nsmul_eq_mul] at sum
  rw [window_outputs_eq S W sparse]
  apply (card_add_le ..).trans
  apply Nat.mul_le_mul_right
  change (I.biUnion _).card≤2*(W+1)*t
  exact sum.trans (by nlinarith [Nat.mul_le_mul_right (2*t) width])

/-- Count the unmarked pairs alongside the explained residues, without any
condition on how many directions in the short window really occur. -/
theorem window_pair_count (S : Finset (ZMod N)) (W : ℕ) (sparse : 3*(S.card+1)^2+16*W≤8*N+4) :
    let count := (windowOutputs S W).card+((S\nearEnds S W).card+1).choose 2
    (S+S).card≤count ∧ count≤(S.card+1).choose 2 := by
  have sub : nearEnds S W⊆S := by
    intro x hx
    obtain ⟨j,_,hit⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hit with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
  simpa only [window_outputs_eq S W sparse] using marked_sum_bounds S (nearEnds S W) sub

/-- Every fixed defect width eventually satisfies the finite size condition
at critical size. -/
theorem fixed_width_sparse {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (k : ι→ℕ)
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => (k i:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2))) (W : ℕ) :
    ∀ᶠ i in l,3*(k i+1)^2+16*W≤8*(M i).val+4 := by
  obtain ⟨lin,quad⟩ := card_limits M k grow size
  filter_upwards [lin.eventually_lt_const (show 0<(1:ℝ)/20 by norm_num),
    quad.eventually_lt_const (show (2:ℝ)<21/10 by norm_num),grow.eventually_ge_atTop (16*W+1)] with i h1 h2 big
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  have a := (div_lt_iff₀ n).mp h1
  have b := (div_lt_iff₀ n).mp h2
  have cap : 16*(W:ℝ)+1≤(M i:ℝ) := by exact_mod_cast big
  have result : 3*((k i:ℝ)+1)^2+16*W≤8*(M i:ℝ)+4 := by nlinarith
  exact_mod_cast result

/-- With critical size and density-one ordinary coverage the output fraction
per unit of defect width tends to zero, uniformly over every width. -/
theorem uniform_width {ι : Type*} {l : Filter ι} (M : ι→ℕ+) (A : ∀ i,Finset (ZMod (M i)))
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) l (𝓝 1))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ i in l,∀ W : ℕ,((windowOutputs (A i) W).card:ℝ)/(M i:ℝ)≤ε*(W+1) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  have diff := vanishing_max_difference M A grow size cover
  have coeff := (diff.mul size).const_mul 2
  simp only [zero_mul,mul_zero] at coeff
  filter_upwards [fixed_width_sparse M (fun i => (A i).card) grow size K,coeff.eventually_lt_const ep] with i sparse small
  intro W
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  by_cases tiny : W≤K
  · have bound := window_max_bound (A i) W (by omega)
    have cap : ((windowOutputs (A i) W).card:ℝ)≤2*(W+1)*(maxDifference (A i):ℝ)*(A i).card := by exact_mod_cast bound
    change 2*((_/Real.sqrt (M i))*(_/Real.sqrt (M i)))<ε at small
    rw [div_mul_div_comm,←sq,Real.sq_sqrt n.le] at small
    have err : 2*(maxDifference (A i):ℝ)*(A i).card≤ε*(M i:ℝ) := by field_simp at small;linarith
    apply (div_le_iff₀ n).mpr
    nlinarith [mul_le_mul_of_nonneg_right err (show (0:ℝ)≤W+1 by positivity)]
  · have count := (windowOutputs (A i) W).card_le_univ
    rw [ZMod.card] at count
    have bound : ((windowOutputs (A i) W).card:ℝ)≤(M i:ℝ) := by exact_mod_cast count
    have wk : (K:ℝ)≤W+1 := by exact_mod_cast (show K≤W+1 by omega)
    have one := (div_lt_iff₀ ep).mp hK
    exact ((div_le_one n).mpr bound).trans (by nlinarith [mul_le_mul_of_nonneg_right wk ep.le])

/-- The same witnesses in the literal Green frequent statement may
simultaneously satisfy the density ceiling for every defect width. -/
theorem green_iff_window_ceiling : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ+ in atTop,∃ A : Finset (ZMod N),A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt N-Real.sqrt 2|<ε ∧ ∀ W : ℕ,
        ((windowOutputs A W).card:ℝ)/N≤ε*(W+1) := by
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
    have both := ((uniform_width M A grow size cover ep).and (Metric.tendsto_nhds.mp size ε ep)).and
      (grow.eventually_ge_atTop n.val)
    obtain ⟨i,⟨cert,close⟩,big⟩ := both.exists
    exact ⟨M i,big,A i,full i,by simpa only [Real.dist_eq] using close,cert⟩
  · intro g ε ep
    apply (g ε ep).mono
    rintro N ⟨A,full,close,_⟩
    exact ⟨A,full,close⟩


#check (Green33.green_33 : Green33StrictReduction.OrdinaryLimit)
#print axioms green_iff_window_ceiling
#print axioms window_max_bound
#print axioms window_pair_count
#print axioms fixed_width_sparse
#print axioms uniform_width
end Green33WindowTiles
