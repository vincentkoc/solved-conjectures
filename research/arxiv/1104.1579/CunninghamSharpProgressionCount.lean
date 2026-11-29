import CunninghamFixedProgressionCutoff

/-! Lower counts in every sufficiently large window, using classical
Bombieri–Vinogradov and an arbitrary fixed reduced class. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Filter Real BrunBlocks PrimeSeedSieve
open scoped Topology
noncomputable section

theorem prime_count_log_lower : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 4*x.primeCounting*log x := by
  have tend : Tendsto (fun x : ℕ => (x:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/8)),
    eventually_ge_atTop 2] with x h hx
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hl := (div_le_iff₀ (log_pos (by linarith : (1:ℝ)<x))).mp (Chebyshev.pi_ge x)
  have hlog : log ((x:ℝ)+1) ≤ 1/8*((x:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1 ≤ (x:ℝ)+1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ x+1)] using h
  have ht : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  nlinarith only [hlog,hl,hx',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) x)]

private theorem analytic_count (k : ℕ) {φ C : ℝ} (hp : 0 < φ) (hc : 0 < C) :
    ∃ c > (0:ℝ), ∀ᶠ x : ℕ in atTop, ∀ (J : ℕ) (S : ℝ),
      (J:ℝ)+1 ≤ log x →
      (x.primeCounting:ℝ)/φ * (1/4 / (∏ q∈x.primesLE, (1-1/(q:ℝ))⁻¹)^k) ≤
        S+((J:ℝ)+1)*(C*x/log x^(k+3)) →
      c*x/log x^(k+1) ≤ S := by
  let L := 2*exp 4
  have lp : 0 < L := by dsimp [L]; positivity
  let c := 1/(32*φ*L^k)
  have cp : 0 < c := by dsimp [c];positivity
  refine ⟨c,cp,?_⟩
  have lt := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [prime_euler_product_log_bounds,prime_count_log_lower,lt.eventually_ge_atTop (C/c),
    eventually_ge_atTop 2] with x eu ch big two
  intro J S jmax lower
  let t := log (x:ℝ)
  have tp : 0<t := log_pos (by exact_mod_cast (show 1<x by omega))
  let P := ∏ q∈x.primesLE,(1-1/(q:ℝ))⁻¹
  have pp : 0 < P := by
    apply prod_pos
    intro q h
    have p : (1:ℝ)<q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr p))
  have pbound : P ≤ L*t := eu.2
  have lhs : 2*(c*x/t^(k+1)) ≤ (x.primeCounting:ℝ)/φ * (1/4/P^k) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by norm_num : 0 ≤ (1/4:ℝ)) (pow_pos pp _) (pow_le_pow_left₀ pp.le pbound _)) (by positivity))
    change (x:ℝ) ≤ 4*x.primeCounting*t at ch
    have div : (x:ℝ)/(4*t) ≤ x.primeCounting :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [ch])
    calc
      _ = ((x:ℝ)/(4*t))/φ * (1/4 / (L*t)^k) := by
        dsimp only [c]
        simp only [pow_succ, mul_pow]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right div hp.le) (by positivity)
  have rhs : ((J:ℝ)+1)*(C*x/t^(k+3)) ≤ c*x/t^(k+1) := by
    change (J:ℝ)+1 ≤ t at jmax
    refine (mul_le_mul_of_nonneg_right jmax (by positivity : 0 ≤ C*x/t^(k+3))).trans ?_
    have cbound := (div_le_iff₀ cp).mp big
    change C ≤ t*c at cbound
    rw [show k+3=k+1+2 by omega, pow_add]
    field_simp
    nlinarith only [cbound]
  change (x.primeCounting:ℝ)/φ*(1/4/P^k) ≤ S+((J:ℝ)+1)*(C*x/t^(k+3)) at lower
  change c*x/t^(k+1) ≤ S
  linarith only [lhs,rhs,lower]

theorem rough_progression_count (bv : BombieriVinogradov) (H k W : ℕ) (hH : 1 < H)
    (hkH : 2*k ≤ H) (wide : 8*k^2 ≤ H) (wp : 0<W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q)) (width : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (units : ∀ q, q.Prime → H < q → ∀ b∈B q, IsUnit b) :
    ∃ c > (0:ℝ), ∀ᶠ x : ℕ in atTop, ∃ J : ℕ,
      (level H J)^(truncationLevel k) ≤ x ∧ x < (level H J)^(2*truncationLevel k) ∧
      c*x/log x^(k+1) ≤ ((survivors x H J W a B).card:ℝ) := by
  obtain ⟨C,hc,err⟩ := weighted_bombieri_vinogradov bv k (k+3) (by omega)
  obtain ⟨c,cp,an⟩ := analytic_count k (φ := (W.totient:ℝ)) (by exact_mod_cast Nat.totient_pos.mpr wp) hc
  refine ⟨c,cp,?_⟩
  filter_upwards [err,an,cutoff_levels (W:=W) hH
    (show 2 ≤ truncationLevel k by dsimp [truncationLevel];omega)] with x herr count bounds
  obtain ⟨J,wZ,lo,hi,jmax⟩ := bounds
  exact ⟨J,lo,hi,count J _ jmax (progression_sieve_count x H J k W hH hkH wide wp a ha away
    B width units wZ lo _ herr)⟩

#print axioms rough_progression_count
end
end CunninghamChain.PrimeModulusSieve
