import Green33SidonCoreMajority
import Green33SidonCoreUniversal
import Green33StrictReduction

/-! The extra Sidon-subset restriction preserves the exact quantifiers in
Green's cyclic two-basis question. -/
namespace Green33SidonCore
open Finset Filter
open scoped Pointwise Topology

/-- At every positive tolerance one can impose the half bound on every Sidon
subset of the same witnesses, without changing the pinned open statement. -/
theorem pinned_iff : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop,∃ A : Finset (ZMod q), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε ∧
      ∀ I⊆A, IsSidon (I : Set (ZMod q)) → (I.card:ℝ)≤(1/2+ε)*A.card := by
  constructor
  · intro H ε ep
    have W (n : ℕ) : ∃ q : ℕ+, n≤q.val ∧ ∃ A : Finset (ZMod q), A+A=univ ∧
        |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<1/((n:ℝ)+1) := by
      obtain ⟨q,ord,A,full,sz⟩ := frequently_atTop.mp
        (H (1/((n:ℝ)+1)) (by positivity)) (Nat.succPNat n)
      exact ⟨q,(Nat.le_succ n).trans ord,A,full,sz⟩
    choose N large A full near using W
    have grow := tendsto_atTop_mono large tendsto_id
    have close : Tendsto (fun n => ((A n).card:ℝ)/Real.sqrt (N n)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _ => abs_nonneg _)
        (fun i => (near i).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have holes : Tendsto (fun n => ((univ\(A n+A n)).card:ℝ)/((N n:ℕ):ℝ)) atTop (𝓝 0) := by
      simp [full]
    have small := critical_half grow A close holes ep
    apply frequently_atTop.mpr
    intro b
    obtain ⟨i,ord,fit,cap⟩ := ((grow.eventually (eventually_ge_atTop b.val)).and
      ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ep).and small)).exists
    exact ⟨N i,ord,A i,full i,(near i).trans fit,cap⟩
  · intro H ε ep
    exact (H ε ep).mono fun q ⟨A,full,sz,_⟩ => ⟨A,full,sz⟩

#print axioms pinned_iff
end Green33SidonCore
