import Green51MeanHammingCentres
import Green53HammingThresholdFrequencies

/-! # The density outside a square-root-shifted Hamming ball -/

open scoped Pointwise

open Finset Filter Topology MeasureTheory ProbabilityTheory Green53BasisHoles Green53MedianQuotientThreshold
namespace Green51DensityRadiusBound
open scoped Classical

noncomputable def normal_radius (z : ℝ) (n : ℕ) := ⌊((n:ℝ)+z*Real.sqrt n)/2⌋₊
noncomputable def normal_tail (z : ℝ) := (gaussianReal 0 1 (Set.Iio (-z))).toReal

theorem identity_frequency (z : ℝ) :
    Tendsto (fun n : ℕ => ((univ.filter fun x : Cube n =>
      ((n:ℝ)-2*(hammingNorm x:ℝ))/Real.sqrt n < -z).card:ℝ)/(2:ℝ)^n) atTop (𝓝 (normal_tail z)) := by
  classical
  let b (n : ℕ) (_ : Unit) := LinearEquiv.refl (ZMod 2) (Cube n)
  let c (n : ℕ) (_ : Unit) := (0 : Cube n)
  have sparse : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have incidence (n : ℕ) (j : Fin n) :
      (univ.filter fun e : Unit×Fin n => b n e.1 (Pi.single j 1) e.2≠0).card≤1 := by
    have eqn : (univ.filter (fun e : Unit×Fin n => b n e.1 (Pi.single j 1) e.2≠0))={((),j)} := by
      ext e
      obtain ⟨⟨⟩,i⟩ := e
      by_cases h : j=i <;> simp [b,Pi.single_apply,h,eq_comm]
    rw [eqn,card_singleton]
  have apart (n : ℕ) : Function.Injective (fun e : Unit×Fin n => Green53WalshSyndromeCounts.row (b n e.1) e.2) := by
    rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ eqn
    by_contra no
    have ne : i≠j := fun h => no (h ▸ rfl)
    have same := congrFun eqn i
    simpa [Green53WalshSyndromeCounts.row,b,Pi.single_apply,ne,Ne.symm ne] using same
  have lim := Green53WalshSyndromeCounts.product_frequency b c (fun _ => 1) sparse
    (Eventually.of_forall incidence) (Eventually.of_forall apart) (fun _ => -z)
  simpa [b,c,normal_tail,hammingDist_zero_right] using lim

theorem radius_frequency {z : ℝ} (hz : 0≤z) : Tendsto (fun n : ℕ => hamming_tail n (normal_radius z n)) atTop (𝓝 (normal_tail z)) := by
  apply (identity_frequency z).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (0:ℝ)<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have norm (x : Cube n) :
      (((n:ℝ)-2*(hammingNorm x:ℝ))/Real.sqrt n < -z) ↔ normal_radius z n<hammingNorm x := by
    rw [div_lt_iff₀ h,normal_radius,Nat.floor_lt (by positivity)]
    constructor <;> intro hx <;> linarith
  rw [hamming_tail,mass]
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  congr 2
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and,norm]

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.normal_radius
#print axioms Green51DensityRadiusBound.normal_tail
#print axioms Green51DensityRadiusBound.identity_frequency
#print axioms Green51DensityRadiusBound.radius_frequency
