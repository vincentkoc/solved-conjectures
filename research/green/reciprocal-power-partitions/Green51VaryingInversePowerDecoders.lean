import Green51InversePowerDimensionGap

/-! # Growing inverse exponents and growing polynomial observation rank -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators Topology

namespace Green51ReciprocalPowers

theorem spectral_cost_le (j d q : ℕ) :
    spectralCost j d q ≤ j.gcd (q-1)*(j+1)*(2*2^(d+1)) := by
  unfold spectralCost
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have first := Nat.mul_le_mul_right (j+1) (Nat.sub_le (2^(d+1)) 1)
  have second := Nat.mul_le_mul_left (2^(d+1)) (show 1 ≤ j+1 by omega)
  calc _ ≤ 2^(d+1)*(j+1)+2^(d+1)*(j+1) := by simpa only [Nat.mul_one] using Nat.add_le_add first second
       _ = _ := by ring

theorem varying_distance (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (j r : ℕ → ℕ) (pos : ∀ n,0 < j n)
    (small : Tendsto (fun n => ((2:ℝ)^(r n))^(2^d)*
      (((j n).gcd (Fintype.card (K n)-1):ℕ):ℝ)*((j n:ℝ)+1)/((Fintype.card (K n):ℝ)-1)) atTop (𝓝 0))
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin (r n) → F)
    (degrees : ∀ n (l : Module.Dual F (Fin (r n) → F)), Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin (r n) → F) → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹^(j n)))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  have zero := small.mul_const (2*2^(d+1):ℝ)
  rw [zero_mul] at zero
  let corr (n : ℕ) := ((∑ x : K n,additive (c n*x⁻¹^(j n))*sign (g n (P n x)):ℤ):ℝ)/(Fintype.card (K n):ℝ)
  have tend : Tendsto corr atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [zero.eventually_lt_const (pow_pos ep (2^(d+1)))] with n hn
    let V := Fin (r n) → F
    let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
    let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
    have vsize : Fintype.card V=2^(r n) := by simp [V,F,Fintype.card_fun]
    have dsize : Fintype.card (Module.Dual F V)=2^(r n) := by
      rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
      simp [V]
    have bound := spectral_decoder_budget (pos n) d (nonzero n) (P n) (degrees n) (g n) (vsize.trans dsize.symm)
    rw [vsize,Nat.cast_pow,Nat.cast_ofNat] at bound
    have hcost : (spectralCost (j n) d (Fintype.card (K n)):ℝ) ≤
        (((j n).gcd (Fintype.card (K n)-1):ℕ):ℝ)*((j n:ℝ)+1)*(2*2^(d+1)) := by
      exact_mod_cast spectral_cost_le (j n) d (Fintype.card (K n))
    have q : 0 ≤ (Fintype.card (K n):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := K n))
    have mid := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (show 0 ≤ ((2:ℝ)^(r n))^(2^d) by positivity)) q
    rw [Real.dist_eq,sub_zero]
    by_contra! bad
    have cap := (pow_le_pow_left₀ ep.le bad (2^(d+1))).trans (bound.trans mid)
    exact hn.not_ge (by convert cap using 1 <;> ring)
  simp_rw [error_identity]
  simpa only [sub_zero,corr,additive] using ((tendsto_const_nhds (x := (1:ℝ))).sub tend).div_const 2

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.spectral_cost_le
#print axioms Green51ReciprocalPowers.varying_distance
