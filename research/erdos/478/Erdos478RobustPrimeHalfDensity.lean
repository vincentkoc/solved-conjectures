import Erdos478HalfCreditAverage

/-! An ordinary lower density for robust half deficits and divergence of their prime mean. -/
namespace Erdos478.HalfDeficitDensity
open Filter Topology Finset PrimeSpacing GapDensity EffectiveResolvent
open scoped Classical
noncomputable section

private theorem ordinary_one (X : ℕ) (pos : 0 < X.primeCounting) :
    ordinary X (1 : ℕ → ℝ) = 1 := by
  change (X.primeCounting:ℝ)⁻¹*(∑ _p∈Nat.primesLE X, (1:ℝ))=1
  simp [Nat.primesLE_card_eq_primeCounting,pos.ne']

private theorem credit_le_test {n b D p : ℕ} (c : ℝ) (d : 0<D) :
    (credit n b c p:ℝ) ≤ (D+b-1:ℕ) + (pairCount n:ℝ)*primeEvent (fun p => D ≤ worstDeficit c b p) p := by
  by_cases high : D ≤ worstDeficit c b p
  · simp only [primeEvent,if_pos high,mul_one]
    have lim : credit n b c p ≤ pairCount n := (min_le_left ..).trans (min_le_right ..)
    have hn : (0:ℝ) ≤ ((D+b-1:ℕ):ℝ) := Nat.cast_nonneg _
    linarith [Nat.cast_le (α:=ℝ) |>.mpr lim]
  · simp only [primeEvent,if_neg high,mul_zero,add_zero]
    have lim : credit n b c p ≤ worstDeficit c b p+b := min_le_right ..
    exact_mod_cast (show credit n b c p ≤ D+b-1 by omega)

theorem eventual_robust_fraction (pit : DegreeOnePrimeIdealTheorem) (b D : ℕ)
    (d : 0<D) {c : ℝ} (hc : 3<c) :
    ∀ᶠ X : ℕ in atTop, 1/(8*((D+b:ℕ):ℝ)) <
      primeFraction X (fun p => D ≤ worstDeficit c b p) := by
  let q := D+b
  let n := 4*q
  have qpos : 0<q := by dsimp [q];omega
  let P := fun p => D ≤ worstDeficit c b p
  have mean := credit_mean pit n b hc
  have close := mean.eventually (lt_mem_nhds (show (n:ℝ)/2-1/2 < n/2 by linarith))
  filter_upwards [close,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X m pr
  let A := countingAverage pit
  have ub : ordinary X (fun p => (credit n b c p:ℝ)) ≤
      ordinary X ((((q-1:ℕ):ℝ) • (1:ℕ→ℝ)) + (pairCount n:ℝ) • primeEvent P) := by
    apply A.mono
    intro p _
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
      (credit_le_test (n:=n) (b:=b) (p:=p) c d)
  simp only [map_add,map_smul,smul_eq_mul,ordinary_one X pr,mul_one,ordinary_event] at ub
  have size : 2*(pairCount n:ℝ)=(n:ℝ)*(n+1) := by exact_mod_cast twice_pairCount n
  have size' : (pairCount n:ℝ)=2*q*(4*q+1) := by
    dsimp [n] at size
    push_cast at size
    linarith
  have qq : (q:ℝ)>0 := Nat.cast_pos.mpr qpos
  have qq' : ((q-1:ℕ):ℝ) = (q:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have nn : (n:ℝ)=4*(q:ℝ) := by simp [n]
  rw [size',qq'] at ub
  rw [nn] at m
  change 1/(8*(q:ℝ)) < primeFraction X P
  apply (div_lt_iff₀ (by positivity)).mpr
  by_contra! small
  have h := mul_le_mul_of_nonneg_right small (show 0≤(4*(q:ℝ)+1) by positivity)
  nlinarith only [m,ub,h,qq]

theorem worst_mean_diverges (pit : DegreeOnePrimeIdealTheorem) (b : ℕ) {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => ordinary X (fun p => (worstDeficit c b p:ℝ))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro z
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(z+b))
  have close := (credit_mean pit n b hc).eventually (lt_mem_nhds (show z+b<(n:ℝ)/2 by linarith))
  filter_upwards [close,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X m pr
  let A := countingAverage pit
  have ub : ordinary X (fun p => (credit n b c p:ℝ)) ≤
      ordinary X ((fun p => (worstDeficit c b p : ℝ)) + (b:ℝ) • (1:ℕ→ℝ)) := by
    apply A.mono
    intro p _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    exact_mod_cast (show credit n b c p ≤ worstDeficit c b p+b from min_le_right ..)
  simp only [map_add,map_smul,smul_eq_mul,ordinary_one X pr,mul_one] at ub
  linarith

#print axioms eventual_robust_fraction
#print axioms worst_mean_diverges
end
end Erdos478.HalfDeficitDensity
