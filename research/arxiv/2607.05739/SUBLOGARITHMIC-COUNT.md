# A sublogarithmic count of integer arctangent sums

Let Aₙ+iBₙ = ∏ₖ₌₁ⁿ(1+ik). For the exact divisibility predicate in the source,

$$
\#\{5\le n\le N:A_n\mid B_n\}=o(\log N).
$$

Ono proved an O(log N) upper bound. The refinement here uses the cubic displacement of the possible integer indices from their geometric locations. The Amdeberhan–Medina–Moll conjecture requires this count to vanish for every N. The little-o estimate allows infinitely many integer values. The source comparison `count_eq_zero_iff_source` checks the interval endpoints and the original divisibility condition. [Ono, *Integer values of tan(arctan 1 + ⋯ + arctan n) are rare*](https://arxiv.org/abs/2607.05739) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean)

## From a phase location to a sparse set of indices

Write Φ(n) = ∑ₖ₌₁ⁿ arctan(1/k), let c = lim (Φ(n)−log n), and set yⱼ = exp(jπ/2−c). The published reduction by @mattdorman places every sufficiently large integer value at n = ⌊yⱼ⌋, with Φ(n)−jπ/2 = arctan(1/m) for the integer quotient m. It also supplies |m| ≥ 2^⌊ⁿ/⁸⌋. Consequently |Φ(n)−jπ/2| ≤ n⁻⁵ at every sufficiently large integer value. The larger set of all phase indices satisfying this last bound already has zero natural density. [Published phase and height proof](https://github.com/lefttosolve2/open-math-agents/pull/9451) · [Earlier exponential height reduction](https://github.com/lefttosolve2/open-math-agents/pull/9015)

For v = n+½ the centered logarithmic expansion has a uniform remainder, proved directly from the phase increments,

$$
0\le \Phi(n)-c-\log v-\frac5{24v^2}+\frac{19}{192v^4}
\le \frac{3000}{n^6}\quad(n\ge1).
$$

The discrete increment of the corrected potential minus arctan(1/n) is nonnegative and at most 3000/n⁷. This follows by differentiating at x = 1/n. The derivative is x⁶(12080+2776x²+71x⁴) divided by 3(4−x²)⁵(1+x²). Telescoping and using the defining logarithmic limit gives the displayed inequality. Along every sequence of narrow phase hits tending to infinity, inversion gives

$$
2n+1=2y_j-\frac5{12 y_j}+\frac{13/192+o(1)}{y_j^3}.
$$

For any fixed spacing d ≥ 1, put g = exp(dπ/2). At three hits j, j+d, j+2d let r₀,r₁,r₂ be the corresponding odd integers 2n+1. Their determinant D = r₀r₂−r₁² is an integer. Put D₀ = −(5/6)(g²+g⁻²−2). The expansion gives

$$
y_j^2(D-D_0)\longrightarrow
\frac{13}{96}\frac{(g^4-1)^2}{g^6}>0.
$$

Thus D tends to D₀ strictly from above. Eventually the interval (D₀, ⌊D₀⌋+1) would contain an integer, which is impossible. Only finitely many three-term progressions occur for each fixed positive spacing. In a window of length K sufficiently far out, the hits therefore form a progression-free set. Mathlib's finite Roth theorem bounds their number by the Roth number r₃(K) = o(K). Partitioning into such windows gives zero density among j. The floor relation bounds the relevant j by O(log N) and each j supplies at most one n. [Mathlib’s finite Roth theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/Corner/Roth.html#rothNumberNat_isLittleO_id)

## Replay and attribution

The five notebook modules prove the centered expansion, the integer determinant obstruction, the unconditional near-grid density and the transfer to the original count under `Placement`. The following supplemental comparison discharges `Placement` using the published exact file. It imports that file under the local module name `ArctanPublishedPhase`. The source SHA-256 is `1578ec9932af6ed6fa37bb4a210892c5979744e3904e1a9c78a4fff535dee818`. [Immutable external source](https://github.com/lefttosolve2/open-math-agents/blob/1b641b6e2f9ba41cad5183d586147120ece52e89/reductions/Arxiv.2607.05739.tan_arctan_sum_not_integer.R3.lean)

```lean
import ArctanSparseIntegerValues
import ArctanPublishedPhase
/-! Assemble the published location and height with the physical counting theorem. -/

noncomputable section
open Real Filter Asymptotics
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

theorem original_grid : ∀ᶠ n : ℕ in atTop, IsIntegerValue n →
    ∃ j : ℕ, row j=n ∧ nearGrid j := by
  filter_upwards [fifth_le_exponential,eventually_ge_atTop (2^64:ℕ),
    eventually_gt_atTop ⌊scale 0⌋₊] with n h5 hn above
  rintro ⟨m,hm⟩
  obtain ⟨j,_,floor,_,_,_,angle⟩ := ArctanPhase.explicit_location (by omega) hm
  change row j=n at floor
  have jpos : 0≤j := by
    by_contra! hj
    have h : scale j≤ scale 0 := by
      apply Real.exp_le_exp.mpr
      simp only [Int.cast_zero,zero_mul]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj.le : (j:ℝ)≤0) (by positivity : 0≤Real.pi/2)]
    exact (not_le_of_gt above) (floor ▸ Nat.floor_mono h)
  refine ⟨j.toNat,by simpa [Int.toNat_of_nonneg jpos] using floor,?_⟩
  unfold nearGrid
  rw [Int.toNat_of_nonneg jpos,floor]
  have big : (2:ℝ)^(n/8)≤|(m:ℝ)| := by
    rw [←Int.cast_abs,←Int.natCast_natAbs]
    exact_mod_cast ArctanGlobal.quotient_exponential hn hm
  have cast : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg jpos
  rw [cast,angle]
  exact (arctan_abs_bound _).trans ((by simpa [abs_div] using
    (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)^5) (h5.trans big))) : |1/(m:ℝ)|≤_)

theorem ordinary :
    (fun N : ℕ => (exceptionalCount N:ℝ)) =o[atTop] (fun N : ℕ => Real.log N) :=
  original_count original_grid

#print axioms Arxiv.«2607.05739».PhaseDeterminant.original_grid
#print axioms Arxiv.«2607.05739».PhaseDeterminant.ordinary
end Arxiv.«2607.05739».PhaseDeterminant
```

An independent Lean 4.33.1 rebuild and kernel replay checked nine modules, including the pinned canonical source, the immutable external proof, the two external declarations used in the assembly, the five notebook modules and the supplemental comparison. All 41 fully qualified reports contain only `propext`, `Classical.choice` and `Quot.sound`.

The earlier reductions include finite checks, congruence filters and the floor-location theorem. The claimed scope here is the sublogarithmic count of original integer indices. The full conjecture remains open. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4812) · [Left to Solve](https://lefttosolve.com/p/Arxiv.2607.05739.tan_arctan_sum_not_integer) · [Existing finite certification](https://github.com/lefttosolve2/open-math-agents/pull/59562)
