import ThetaNaturalPrimeMeans

/-! The relative location p/X is uniform in every fixed reduced prime progression. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPrimeCutoffDilation
open ThetaNaturalPrimeMeans ThetaPrimeDensity

def scale (a : ℝ) (X : ℕ) := ⌊a*(X:ℝ)⌋₊
def count (q r X : ℕ) := (primeSet (fun p => p%q=r) X).card

lemma grows {a : ℝ} (ha : 0<a) : Tendsto (scale a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

lemma ratio {a : ℝ} (ha : 0<a) : Tendsto (fun X : ℕ => (scale a X:ℝ)/X) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop

lemma log_ratio {a : ℝ} (ha : 0<a) :
    Tendsto (fun X : ℕ => log (scale a X)/log X) atTop (𝓝 1) := by
  have L := ((continuousAt_log ha.ne').tendsto.comp (ratio ha)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have A := L.const_add 1
  rw [add_zero] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop 1,(grows ha).eventually_gt_atTop 0] with X hX hs
  have xp : 1<(X:ℝ) := by exact_mod_cast hX
  have sp : 0<(scale a X:ℝ) := by exact_mod_cast hs
  change 1+log ((scale a X:ℝ)/X)/log X=_
  rw [log_div sp.ne' (zero_lt_one.trans xp).ne']
  field_simp [(log_pos xp).ne']
  ring

theorem classes (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {a : ℝ} (ha : 0<a) :
    Tendsto (fun X => (count q r (scale a X):ℝ)/count q r X) atTop (𝓝 a) := by
  have h : Tendsto (fun X : ℕ => (count q r X:ℝ)*log X/X) atTop (𝓝 (1/(q.totient:ℝ))) :=
    prime_count_of_mangoldt (hAP hq hu hr)
  have pos : 0<(1/(q.totient:ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have S := (((h.comp (grows ha)).div h pos.ne').mul (ratio ha)).div (log_ratio ha) one_ne_zero
  rw [div_self pos.ne',one_mul,div_one] at S
  apply S.congr'
  filter_upwards [eventually_gt_atTop 1,(grows ha).eventually_gt_atTop 1,h.eventually_const_lt pos] with X hx hs hc
  have xp : 1<(X:ℝ) := by exact_mod_cast hx
  have sp : 1<(scale a X:ℝ) := by exact_mod_cast hs
  have cp : (count q r X:ℝ)≠0 := by intro hz;rw [hz,zero_mul,zero_div] at hc;exact lt_irrefl _ hc
  dsimp only [Function.comp_apply,Pi.div_apply]
  field_simp [(log_pos xp).ne',(log_pos sp).ne',cp,(zero_lt_one.trans xp).ne',(zero_lt_one.trans sp).ne']

lemma count_grows (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    Tendsto (fun X => (count q r X:ℝ)) atTop atTop := by
  have P := class_prime_density hAP hq hu hr
  have z := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have nz := z.eventually_gt_atTop 0
  have H := P.pos_mul_atTop (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))) z
  apply H.congr'
  filter_upwards [nz] with X hx
  exact div_mul_cancel₀ _ (ne_of_gt hx)

#print axioms classes
end Arxiv.«2501.03234».ThetaPrimeCutoffDilation
