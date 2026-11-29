import Green51BinomialLayerPairs
import Green50HammingDensity
import Green51CriticalWindow

/-! # A finite bound from the middle layers of a Hamming ball -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51HammingCapacity

/-- The two tails of the binomial row have the same mass. -/
theorem middle_identity {n r d : ℕ} (shape : n=2 * r + d + 1) :
    2 * (Green50Sharp.ball n r).card + (∑ i ∈ Ico (r + 1) (n - r), n.choose i) = 2^n := by
  rw [Green50HammingDensity.ball_count]
  have tail : (∑ i ∈ Ico (n - r) (n + 1), n.choose i) = ∑ i ∈ range (r + 1), n.choose i := by
    have flip (i) (hi : i ∈ range (r + 1)) : n.choose (n - i)=n.choose i :=
      Nat.choose_symm (by have := mem_range.mp hi; omega)
    rw [← sum_congr rfl flip, range_eq_Ico, sum_Ico_reflect (fun i => n.choose i) 0 (n:=n) (m:=r + 1) (by omega)]
    congr 2 <;> omega
  have first := sum_range_add_sum_Ico (fun i => n.choose i) (show r + 1 ≤ n - r by omega)
  have last := sum_range_add_sum_Ico (fun i => n.choose i) (show n - r ≤ n + 1 by omega)
  rw [Nat.sum_range_choose, tail, ←first] at last
  omega

/-- Half of the central mass in either parity. -/
noncomputable def central (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / (2 * 2^n)

theorem central_even (k : ℕ) : central (2 * k)=Green51Hyperplane.halfLayer k := by
  simp [central, Green51Hyperplane.halfLayer]

theorem central_odd (k : ℕ) : central (2 * k + 1)=Green51Hyperplane.halfLayer (k + 1) := by
  have same : (2 * k + 1).choose (k + 1)=(2 * k + 1).choose k := by
    rw [← show 2 * k + 1 - k=k + 1 by omega, Nat.choose_symm (by omega)]
  have step : (2 * (k + 1)).choose (k + 1) = 2 * ((2 * k + 1).choose k) := by
    rw [show 2 * (k + 1)=(2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
    change _ + (2 * k + 1).choose (k + 1) = _
    rw [same]
    omega
  unfold central Green51Hyperplane.halfLayer
  rw [show (2 * k + 1) / 2=k by omega, step, show 2 * (k + 1)=(2 * k + 1) + 1 by omega, pow_succ]
  push_cast
  ring

theorem central_sqrt (n : ℕ) :
    Real.sqrt n * central n < 1 / Real.sqrt (2 * Real.pi) := by
  let k := n / 2
  by_cases h : n%2=0
  · have eq : n=2 * k := by dsimp [k]; omega
    rw [eq, central_even]
    simpa using Green51Hyperplane.even_layer_strict k
  · have eq : n=2 * k + 1 := by dsimp [k]; omega
    rw [eq, central_odd]
    have low : ((2 * k + 1:ℕ):ℝ) ≤ 2 * (k + 1:ℝ) := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt low) (Green51Hyperplane.halfLayer_pos _).le).trans_lt
      (by simpa using Green51Hyperplane.even_layer_strict (k + 1))

/-- A ball losing at least two middle layers saves a full dimension in the Wallis estimate. -/
theorem ball_mass {n r d : ℕ} (shape : n=2 * r + d + 1) (hd : 2 ≤ d) :
    1 / 2 - (d:ℝ) * central (n + 1) ≤ (Green50Sharp.ball n r).dens := by
  let S := Ico (r + 1) (n - r)
  have count : S.card=d := by dsimp [S]; rw [Nat.card_Ico]; omega
  have bound := several_layers n S (by omega)
  rw [count] at bound
  have eq := middle_identity shape
  change 2 * (Green50Sharp.ball n r).card + (∑ i ∈ S, n.choose i) = 2^n at eq
  have nat : 2 * (2^n) ≤ 4 * (Green50Sharp.ball n r).card + d * (n + 1).choose ((n + 1) / 2) := by omega
  have real : 2 * ((2:ℝ)^n) ≤ 4 * ((Green50Sharp.ball n r).card:ℝ) + (d:ℝ) * ((n + 1).choose ((n + 1) / 2):ℝ) := by
    exact_mod_cast nat
  rw [nnratCast_dens]
  simp only [Green50Downsets.Cube, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  unfold central
  rw [pow_succ]
  have nz : (2:ℝ)^n≠0 := by positivity
  field_simp
  nlinarith only [real]

/-- A single middle - layer bound suffices along ranks of the original ball. -/
theorem ball_mass_unshifted {n r d : ℕ} (shape : n=2 * r + d + 1) :
    1 / 2 - (d:ℝ) * central n ≤ (Green50Sharp.ball n r).dens := by
  let S := Ico (r + 1) (n - r)
  have row := sum_le_sum (s:=S) (fun i _ => Nat.choose_le_middle i n)
  have count : S.card=d := by dsimp [S]; rw [Nat.card_Ico]; omega
  rw [sum_const, count, nsmul_eq_mul] at row
  change (∑ i ∈ S, n.choose i) ≤ d * n.choose (n / 2) at row
  have eq := middle_identity shape
  change 2 * (Green50Sharp.ball n r).card + (∑ i ∈ S, n.choose i) = 2^n at eq
  have nat : 2^n ≤ 2 * (Green50Sharp.ball n r).card + d * n.choose (n / 2) := by omega
  have real : (2:ℝ)^n ≤ 2 * ((Green50Sharp.ball n r).card:ℝ) + (d:ℝ) * (n.choose (n / 2):ℝ) := by
    exact_mod_cast nat
  rw [nnratCast_dens]
  simp only [Green50Downsets.Cube, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
  unfold central
  have nz : (2:ℝ)^n≠0 := by positivity
  field_simp
  nlinarith only [real]

end Green51HammingCapacity

#print axioms Green51HammingCapacity.middle_identity
#print axioms Green51HammingCapacity.central
#print axioms Green51HammingCapacity.central_even
#print axioms Green51HammingCapacity.central_odd
#print axioms Green51HammingCapacity.central_sqrt
#print axioms Green51HammingCapacity.ball_mass
#print axioms Green51HammingCapacity.ball_mass_unshifted
