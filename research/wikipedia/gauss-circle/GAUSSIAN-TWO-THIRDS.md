# The two-thirds bound for the Gauss circle error

For real radii tending to infinity, the original closed-disk lattice count satisfies
\[
 \big|N(R)-\pi R^2\big|=O(R^{2/3}).
\]
This is the classical two-thirds estimate. The pinned conjecture asks for an exponent \(1/2+o(1)\). The unconditional declaration below uses the Fourier estimates in Sky's formal Hardy–Landau proof, ported by senamakel. The seven notebook modules prove the transfer and compare its conclusion with the original \(E\). [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/GaussCircleProblem.lean) · [Sierpiński's 1906 paper, volume contents](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-number-pmf-1906-17-1) · [Original Lean proof](https://github.com/ChironTheCentaur/rh-lab-divisor-problem/blob/80d65168002a5c5903c5808f619f23f21a21f632/HardyOmegaFC/CircleHardy.lean) · [Accepted port](https://github.com/lefttosolve2/open-math-agents/pull/2895)

## Recovering the unsmoothed count

Write \(\phi_\delta(u)=\delta^{-1}\exp(-\pi u^2/\delta^2)\), \(M_\delta F(R)=\int\phi_\delta(u)F(R+u)\,du\), and \(c=e^{-\pi}\). For increasing \(F\), the two factors in
\[
 [\phi_\delta(u-\delta)-c\phi_\delta(u)] [F(R+u)-F(R)]
\]
have the same sign. Integrating this inequality and its reflection gives
\[
 M_\delta F(R-\delta)-cM_\delta F(R)
 \ \le\ (1-c)F(R)\ \le\
 M_\delta F(R+\delta)-cM_\delta F(R).
\]
The bracket uses a shift of exactly one width even though the Gaussian has unbounded support. It applies at radii where the closed-disk count jumps. [Sign calculation](GaussCircleGaussianBracket.lean) · [Integral bracket](GaussCircleMonotoneBracket.lean)

For an integer \(m\ge1\) and \(\delta m=2\), the absolute Fourier mass in the published smoothing formula is at most \(52\sqrt m\). The square shell of radius \(j\) contains \(8j\) lattice points. Each nonzero point contributes at most \(j^{-3/2}\), giving at most \(16\sqrt m\) inside the box. The published Gaussian tail accounts for the rest. The summed nonzero-mode errors are bounded uniformly because \(\sum_{k\ne0}\|k\|^{-5/2}\) converges. The zero mode differs from the averaged disk area by at most four. The averaged area itself equals \(\pi R^2+\delta^2/2\). [Shell count](GaussCircleSquareShells.lean) · [Zero mode](GaussCircleZeroMode.lean) · [Area moment](GaussCircleGaussianArea.lean)

Choose \(m=\lceil R^{1/3}\rceil\) and \(\delta=2/m\). The area changes by \(O(R\delta)\) over the bracket. The nonzero Fourier modes cost \(O(\sqrt R\sqrt m)\). Both are \(O(R^{2/3})\). The external port states its final Hardy expansion for \(\delta\ge1/\log R\). Its coefficient bounds and Poisson identity already hold for every \(0<\delta\le1\), which is the range used here. [Scale and transfer](GaussCirclePointwiseScale.lean) · [Canonical comparison](GaussCircleOriginalUpper.lean)

## Exact external specialization

Save the immutable port as `GaussCircleHardyOMA.lean` and build it against the pinned canonical source. Its SHA-256 is `6eacc716f82a6c11564808a0074a063120dbdaec8fcaa912cb6381fb02023a5f`. The port credits Sky (ChironTheCentaur) as the original author and senamakel for the port. The three supplemental modules below use those exact bytes. Each can be replayed at its stated module name after its imports. [Immutable source](https://github.com/lefttosolve2/open-math-agents/blob/97ed33b6f869b4318cf2d5a59e9810deadef2b65/proofs/GaussCircleProblem.error_not_isLittleO.lean) · [DeepMind proof discussion](https://github.com/google-deepmind/formal-conjectures/pull/8381)

### GaussCircleHardyFrequency

`a0a46f1c020abf13dcc1645e98e5534a75950aa62f0d023f1828ddd36d4a1c27` (SHA-256). The exact source prints the following standard-axiom reports.

- `GaussCircleProblem.DiskSmoothing.point_weight` uses `Classical.choice`, `Quot.sound`, `propext`.
- `GaussCircleProblem.DiskSmoothing.mass_bound` uses `Classical.choice`, `Quot.sound`, `propext`.

```lean
import GaussCircleHardyOMA
import GaussCircleSquareShells
/-! Comparison with the immutable Hardy--Landau proof on the campaign pin. -/
noncomputable section
open Finset Real OMAPort_Circle OMAPort_Circle.HardyC1
namespace GaussCircleProblem.DiskSmoothing

theorem point_weight (δ : ℝ) (k : ℤ × ℤ) (pos : 0 < SquareShells.radius k) :
    v δ k ≤ ((SquareShells.radius k:ℝ)*√(SquareShells.radius k))⁻¹ := by
  let r : ℝ := SquareShells.radius k
  have rp : 0<r := by dsimp [r];exact_mod_cast pos
  have nz : k≠0 := by rintro rfl;simp [SquareShells.radius] at pos
  have rad : (SquareShells.radius k)^2 ≤ nn k := by
    unfold SquareShells.radius nn
    rcases le_total k.1.natAbs k.2.natAbs with h|h <;> simp [max_eq_left,max_eq_right,h]
  have rr : r^2 ≤ nn k := by dsimp [r];exact_mod_cast rad
  have H := v_le_of_le (δ:=δ) nz (sq_pos_of_pos rp) rr
  have expb : Real.exp (-π*δ^2*r^2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have p : 0 ≤ π*δ^2*r^2 := by positivity
    linarith)
  have le := H.trans (mul_le_of_le_one_right (Real.rpow_nonneg (sq_nonneg r) _) expb)
  change _ ≤ (r*√r)⁻¹
  calc
    _ ≤ (r^2) ^ (-(3/4:ℝ)) := le
    _ = (r*√r)⁻¹ := by
      rw [← Real.rpow_natCast r 2,← Real.rpow_mul rp.le,show ((2:ℕ):ℝ)* -(3/4)= -(1+1/2) by norm_num,
        Real.rpow_neg rp.le,Real.rpow_add rp,Real.rpow_one,←Real.sqrt_eq_rpow]

theorem mass_bound {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (exact_width : δ^2*((m:ℝ)^2)=4) :
    (∑' k,v δ k) ≤ 52*√(m:ℝ) := by
  have hM : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
  have hw : δ^2*((m^2:ℕ):ℝ)=4 := by simpa using exact_width
  have near := SquareShells.shell_sum (v δ) (by simp [v]) (point_weight δ) m
  have aux (F : Finset (ℤ × ℤ)) := sum_v_le hM hw F
  have ee : exp (-(4*π))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have root : (((m^2:ℕ):ℝ))^(1/4:ℝ)=√(m:ℝ) := by
    rw [Nat.cast_pow,←Real.rpow_natCast (m:ℝ) 2,←Real.rpow_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
    norm_num
  apply (summable_v hM hw).tsum_le_of_sum_le
  intro F
  have H := aux F
  rw [Nat.sqrt_eq',root] at H
  change ∑ k∈SquareShells.box m,v δ k ≤ _ at near
  have tail := mul_le_of_le_one_right (show 0≤36*√(m:ℝ) by positivity) ee
  change ∑ k∈box m,v δ k ≤ _ at near
  linarith

#print axioms GaussCircleProblem.DiskSmoothing.point_weight
#print axioms GaussCircleProblem.DiskSmoothing.mass_bound
end GaussCircleProblem.DiskSmoothing
```

### GaussCircleHardySmoothed

`1058a7be1c44459885742d827873034c8d8fef74d21ddeb06130b463da7804b5` (SHA-256). The exact source prints the following standard-axiom reports.

- `GaussCircleProblem.DiskSmoothing.smoothed_bound` uses `Classical.choice`, `Quot.sound`, `propext`.

```lean
import GaussCircleHardyFrequency
import GaussCircleGaussianArea
import GaussCircleZeroMode
/-! Uniform smoothed estimate for the first two moments of the original circular lattice count. -/
noncomputable section
open MeasureTheory Real OMAPort_Circle OMAPort_Circle.HardyC1 OMAPort_Circle.HardyC5
open GaussCircleProblem.GaussianBracket
namespace GaussCircleProblem.DiskSmoothing

theorem smoothed_bound {δ R : ℝ} {m : ℕ} (hm : 1 ≤ m) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (width : δ^2*(m:ℝ)^2=4) (hR : 2 ≤ R) :
    |average δ (fun t => (N t:ℝ)) R - π*R^2| ≤
      5+130*(∑' k,q5 k)+52*√R*√(m:ℝ) := by
  have hM : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
  have hw : δ^2*((m^2:ℕ):ℝ)=4 := by simpa using width
  let B := √R/π
  have bp : 0≤B := by dsimp [B];positivity
  have mass := mass_bound hm width
  have main : (∫ u,phi δ u*(R+u)^2)=R^2+δ^2/(2*π) := by
    have h := shifted_square (δ:=δ) R (integrable_phi hd) (integral_phi hd) (HardyC2.integrable_phi_mul_sq hd hd1) (integrable_phi_shift_sq hd hd1 R)
    change (∫ u,phi δ u*(R+u)^2)=R^2+∫ u,phi δ u*u^2 at h
    rwa [integral_phi_mul_sq hd hd1] at h
  have hzero := What_zero_sub hd hd1 hR
  rw [main] at hzero
  have simp0 : π*(R^2+δ^2/(2*π))=π*R^2+δ^2/2 := by field_simp
  rw [simp0] at hzero
  have at0 : |HardyC2.What δ R 0-π*R^2| ≤ 5 := by
    rw [abs_le] at hzero ⊢
    constructor <;> nlinarith [sq_nonneg δ,mul_self_le_mul_self hd.le hd1]
  have rem (k : ℤ × ℤ) (hk : k≠0) : |HardyC2.What δ R k| ≤ B*v δ k+130*q5 k := by
    have err := abs_What_sub_le hd hd1 hR hk
    change |HardyC2.What δ R k-B*w δ R k| ≤ 130*q5 k at err
    have tri := abs_sub_le (HardyC2.What δ R k) (B*w δ R k) 0
    simp only [sub_zero,abs_mul,abs_of_nonneg bp] at tri
    linarith [mul_le_mul_of_nonneg_left (abs_w_le δ R k) bp]
  have H := zero_mode_bound (HardyC2.What δ R) (v δ) (fun k => 130*q5 k)
    (summable_v hM hw) (summable_q5.mul_left _) (v_nonneg δ) (fun k => mul_nonneg (by norm_num) (q5_nonneg k)) bp at0 rem
  change |(∫ u,phi δ u*(N (R+u):ℝ))-π*R^2| ≤ _
  rw [HardyC2.smoothed_poisson hd hd1 H.1]
  have sl := H.2
  rw [tsum_mul_left] at sl
  have coeff : B ≤ √R := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have M := (mul_le_mul_of_nonneg_left mass bp).trans (mul_le_mul_of_nonneg_right coeff (by positivity))
  nlinarith

#print axioms GaussCircleProblem.DiskSmoothing.smoothed_bound
end GaussCircleProblem.DiskSmoothing
```

### GaussCircleOrdinaryUpper

`c64c4794fb264663c6ffda6206d829097c8c269319ba174c43ad13fff532c502` (SHA-256). The exact source prints the following standard-axiom reports.

- `GaussCircleProblem.DiskSmoothing.two_thirds` uses `Classical.choice`, `Quot.sound`, `propext`.

```lean
import GaussCircleOriginalUpper
import GaussCircleHardySmoothed
noncomputable section
open MeasureTheory Real Filter Asymptotics OMAPort_Circle OMAPort_Circle.HardyC1 OMAPort_Circle.HardyC5
namespace GaussCircleProblem.DiskSmoothing

theorem two_thirds : E =O[atTop] (fun R : ℝ => R^(2/3:ℝ)) := by
  apply original_of_smoothed_count (D:=5+130*(∑' k,q5 k)) (by have h : 0 ≤ ∑' k,q5 k := tsum_nonneg q5_nonneg;positivity) N_mono
  · intro δ dp d1
    exact ⟨integrable_phi dp,integral_phi dp,integrable_phi_N dp d1⟩
  · intro m δ R mp dp d1 w rr
    exact smoothed_bound mp dp d1 w rr

#print axioms GaussCircleProblem.DiskSmoothing.two_thirds
end GaussCircleProblem.DiskSmoothing
```

The independent replay rebuilt and kernel-checked 13 objects on Lean 4.33.1, including the pinned declaration, the published proof, its axiom probe, the seven notebook sources and the three supplemental modules. All 27 requested declaration reports use only standard axioms.
