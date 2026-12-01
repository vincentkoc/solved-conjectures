import Green51InversePowerDecoders
import Green51DecodedTracePartitions

/-! # Error one half for an increasing number of polynomial coordinates -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green51QuarticGraphs Green53PolynomialColours Green51ReciprocalCubes
open scoped Classical BigOperators Topology

namespace Green51ReciprocalPowers

theorem dimension_budget (d r m : ℕ) (pos : 0 < m) (room : r*2^d ≤ m) {C : ℝ} (nonneg : 0 ≤ C) :
    ((2:ℝ)^r)^(2^d)*C/(2^m-1) ≤ (2*C)/2^(m-r*2^d) := by
  have two : (2:ℝ) ≤ 2^m := by simpa using pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) pos
  have one : (0:ℝ)<2^m-1 := by linarith
  rw [div_le_div_iff₀ one (by positivity),←pow_mul]
  calc (2:ℝ)^(r*2^d)*C*2^(m-r*2^d) = C*2^m := by
          rw [mul_comm _ C,mul_assoc,←pow_add,Nat.add_sub_of_le room]
       _ ≤ _ := by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr two)]

theorem gap_correlation {j : ℕ} (pos : 0<j) (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (m r : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n) = m n)
    (gap : Tendsto (fun n => m n-r n*2^d) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin (r n) → F)
    (degrees : ∀ n (l : Module.Dual F (Fin (r n) → F)),Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin (r n) → F) → F) :
    Tendsto (fun n => ((∑ x : K n,additive (c n*x⁻¹^j)*sign (g n (P n x)):ℤ):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 0) := by
  classical
  have denom := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp gap
  have small := (tendsto_const_nhds (x := 2*(cost j d:ℝ))).div_atTop denom
  rw [Metric.tendsto_nhds]
  intro ε ep
  filter_upwards [gap.eventually_ge_atTop 1,small.eventually_lt_const (pow_pos ep (2^(d+1)))] with n hn cap
  let V := Fin (r n) → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have vsize : Fintype.card V = 2^(r n) := by simp [V,F,Fintype.card_fun]
  have dsize : Fintype.card (Module.Dual F V) = 2^(r n) := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
    simp [V]
  have card : Fintype.card (K n) = 2^(m n) := by
    rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card]
  have raw := decoder_budget pos d (nonzero n) (P n) (degrees n) (g n) (vsize.trans dsize.symm)
  rw [vsize,card] at raw
  simp only [Nat.cast_pow,Nat.cast_ofNat] at raw
  change 1 ≤ m n-r n*2^d at hn
  have quantitative := raw.trans (dimension_budget d (r n) (m n) (by omega) (by omega) (Nat.cast_nonneg _))
  rw [Real.dist_eq,sub_zero,card,Nat.cast_pow,Nat.cast_ofNat]
  by_contra! bad
  exact (not_lt_of_ge ((pow_le_pow_left₀ ep.le bad _).trans quantitative)) cap

theorem gap_distance {j : ℕ} (pos : 0<j) (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (m r : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n) = m n)
    (gap : Tendsto (fun n => m n-r n*2^d) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin (r n) → F)
    (degrees : ∀ n (l : Module.Dual F (Fin (r n) → F)),Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin (r n) → F) → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹^j))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have corr := gap_correlation pos d K m r dim gap c nonzero P degrees g
  simp_rw [error_identity]
  simpa only [sub_zero,additive] using ((tendsto_const_nhds (x := (1:ℝ))).sub corr).div_const 2

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.dimension_budget
#print axioms Green51ReciprocalPowers.gap_correlation
#print axioms Green51ReciprocalPowers.gap_distance
