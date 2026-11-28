import Green33BinomialSlideLaw
import Green33FixedKernelConcentration
import Green33DivisibleOrder
import Green33RobustCyclicLift

/-! Exact fixed-kernel versions of the pinned existence predicate. -/
open Finset Filter Green33LayerSlides Green33StrictReduction Green33SlideConcentration
open scoped Pointwise Topology
namespace Green33KernelLaw

/-- Green's assertion is equivalent to strict witness sequences at
every fixed kernel order, with the binomial PGF and typical coverage on
the same witnesses. -/
theorem green_iff_fixed_binomial : OrdinaryLimit ↔
    ∀ K : ℕ+, ∃ m : ℕ → ℕ+, ∃ T : ∀ i, Finset (ZMod (m i*K)),
      Tendsto (fun i => (m i*K).val) atTop atTop ∧ (∀ i, StrictCover (T i)) ∧
      Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt ((m i*K).val)) atTop (𝓝 (Real.sqrt 2)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun i => slideTail (Green33RobustLifts.projection (m i) K) (T i)
        (1-(1-1/(K : ℝ))^K.val) ε) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        |repPGF (Green33RobustLifts.projection (m i) K) (T i) z - (1+(z-1)/(K : ℝ))^K.val| < ε := by
  classical
  have cover {N : ℕ+} (A : Finset (ZMod N)) (h : StrictCover A) : A+A=univ := by
    apply eq_univ_of_forall
    intro y; obtain ⟨a,ha,b,hb,_,rfl⟩ := h y; exact add_mem_add ha hb
  constructor
  · intro g K
    let δ (i : ℕ) : ℝ := 1/((i : ℝ)+1)
    have pos (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
    have tiny : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have pick (i : ℕ) : ∃ m : ℕ+, ∃ A : Finset (ZMod (m*K)),
        i ≤ (m*K).val ∧ StrictCover A ∧ |(A.card : ℝ)/Real.sqrt (m*K).val-Real.sqrt 2| < δ i := by
      have frequent := Green33DivisibleOrder.green_iff_divisible_strict.mp g K (δ i) (pos i)
      obtain ⟨N,big,⟨w,dw⟩,A,strict,near⟩ := frequently_atTop.mp frequent ⟨i+1,by omega⟩
      have wp : 0 < w := by
        by_contra! hw
        have zero : w = 0 := by omega
        rw [zero,mul_zero] at dw
        exact N.ne_zero dw
      let m : ℕ+ := ⟨w,wp⟩
      have eq : N=m*K := Subtype.ext (dw.trans (Nat.mul_comm _ _))
      subst N
      exact ⟨m,A,(Nat.le_succ i).trans big,strict,near⟩
    choose m T large strict near using pick
    have grow := tendsto_atTop_mono large tendsto_id
    have crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt ((m i*K).val)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (near i).le) tiny
    have dense : Tendsto (fun i => ((T i+T i).card : ℝ)/((m i*K).val : ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro i
      apply Eq.symm
      apply (div_eq_one_iff_eq (by exact_mod_cast (m i*K).ne_zero)).mpr
      exact_mod_cast ((congrArg Finset.card (cover (N:=m i*K) (T i) (strict i))).trans
        (card_univ.trans (ZMod.card _)))
    refine ⟨m,T,grow,strict,crit,?_,?_⟩
    · exact fixed_kernel_typical (fun i => m i*K) m T (fun i => Green33RobustLifts.projection (m i) K)
        (fun i => Green33RobustLifts.onto _ _) K (fun i => Green33RobustLifts.kernel_order _ _) grow crit dense
    · exact fixed_binomial_pgf (fun i => m i*K) m T (fun i => Green33RobustLifts.projection (m i) K)
        (fun i => Green33RobustLifts.onto _ _) K (fun i => Green33RobustLifts.kernel_order _ _) grow crit dense
  · intro g ε ep
    obtain ⟨m,T,grow,strict,crit,_⟩ := g 1
    apply frequently_atTop.mpr
    intro R
    obtain ⟨i,hi,near⟩ := ((grow.eventually (eventually_ge_atTop R.val)).and (Metric.tendsto_nhds.mp crit ε ep)).exists
    exact ⟨m i*1,hi,T i,cover (N:=m i*1) (T i) (strict i),by rw [Real.dist_eq] at near;convert near using 1;norm_cast⟩
#print axioms green_iff_fixed_binomial
end Green33KernelLaw
