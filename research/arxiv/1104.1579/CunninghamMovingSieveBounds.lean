import CunninghamMovingSieveMass

/-! For a moving subpower cutoff, tuned block estimates have a relative
main-term error tending to zero as the fixed tuning parameter increases. -/
namespace CunninghamChain.PrimeModulusSieve
open Filter Finset Real BrunBlocks PrimeSeedSieve
open scoped Topology
noncomputable section

theorem moving_bounds {z : ℕ → ℕ} (sub : Subpower z) (bv : BombieriVinogradov)
    {H k W : ℕ} (hH : 1<H) (hkH : 2*k≤H) (wide : 8*k^2≤H) (wp : 0<W)
    (a : ZMod W) (unit : IsUnit a) (away : ∀ q, q.Prime → H<q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q)) (width : ∀ q, q.Prime → H<q → (B q).card≤k)
    (hu : ∀ q, q.Prime → H<q → ∀ b∈B q, IsUnit b) (t : ℕ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ x : ℕ in atTop,
      let N := ((partialSurvivors x H (z x) W a B).card:ℝ)
      let main := progressionMass x H (z x) W B
      0 < main ∧ (1-bandError t-η)*main ≤ N ∧ (1-bandError t)*(N-η*main) ≤ main := by
  obtain ⟨c,cp,lower⟩ := eventual_mass_lower hH.le wide wp B width
  obtain ⟨C,Cp,err⟩ := weighted_bombieri_vinogradov bv k (k+4) (by omega)
  filter_upwards [subpower_levels sub H W (tunedLevel k t) hH,err,lower,
    absorb_moving_error k cp Cp ep,sub.2 1,eventually_ge_atTop 2] with x window he mass absorb zx hx
  obtain ⟨J,zle,wle,cap,depth⟩ := window
  simp only [pow_one] at zx
  let N := ((partialSurvivors x H (z x) W a B).card:ℝ)
  let Y := progressionMass x H (z x) W B
  let δ := bandError t
  let D := C*x/log x^(k+4)
  have xl : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have xp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have dp : 0≤D := by dsimp [D];positivity
  have floor := mass (z x) zx
  change c*x/log x^(k+1) ≤ Y at floor
  have error : (2*log x+1)*D ≤ η*Y := absorb.trans (mul_le_mul_of_nonneg_left floor ep.le)
  have lowErr := (mul_le_mul_of_nonneg_right depth dp).trans error
  have upErr : D ≤ η*Y := (le_mul_of_one_le_left dp (by linarith : 1≤2*log x+1)).trans error
  have counts := tuned_progression_bounds x H J k W t hH hkH wp a unit away (clip (z x) B)
    (fun q qp above => by by_cases le : q≤z x <;> simp [clip,le,width q qp above])
    (fun q qp above b hb => by
      by_cases le : q≤z x
      · exact hu q qp above b (by simpa [clip,le] using hb)
      · simp [clip,le] at hb) wle cap D he
  rw [clipped_survivors hH.le zle,clipped_density zle] at counts
  have low := counts.1
  have high := counts.2
  change (x.primeCounting:ℝ)/W.totient*((1-δ)*partialDensity H (z x) B) ≤ N+(J+1)*D at low
  change (1-δ)*(N-D) ≤ Y at high
  change 0<Y ∧ (1-δ-η)*Y ≤ N ∧ (1-δ)*(N-η*Y) ≤ Y
  have first : (1-δ)*Y ≤ N+(J+1)*D := by
    simpa only [Y,progressionMass,mul_assoc,mul_left_comm,mul_comm] using low
  have pos : 0 ≤ 1-δ := by have := (bandError_bounds t).2;dsimp [δ];linarith
  exact ⟨lt_of_lt_of_le (by positivity) floor,by linarith only [first,lowErr],
    (mul_le_mul_of_nonneg_left (sub_le_sub_left upErr _) pos).trans high⟩

#print axioms moving_bounds
end
end CunninghamChain.PrimeModulusSieve
